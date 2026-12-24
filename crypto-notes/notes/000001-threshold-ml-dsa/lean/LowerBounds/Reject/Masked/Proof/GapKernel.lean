import LowerBounds.Reject.Masked.Proof.Normal
/-! # Positive kernels, and the kernel behind the gap -/
noncomputable section
namespace LowerBounds.Reject.Masked.Gap
open Real Finset Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι]

/-- A symmetric table whose quadratic form is not negative. -/
def Pos (M : ι → ι → ℝ) : Prop := (∀ i j, M i j = M j i) ∧ ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * M i j

theorem pos_iff {M : ι → ι → ℝ} : Pos M ↔ (Matrix.of M).PosSemidef := by
  have e : ∀ c : ι → ℝ, star c ⬝ᵥ (Matrix.of M *ᵥ c) = ∑ i, ∑ j, c i * c j * M i j := fun c => by
    simp only [dotProduct, mulVec, of_apply, star_trivial, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [posSemidef_iff_dotProduct_mulVec]
  refine and_congr ⟨fun h => ?_, fun h i j => ?_⟩ (forall_congr' fun c => by rw [e])
  · ext i j; simp [h i j]
  · simpa using (h.apply j i)

theorem Pos.mul {M N : ι → ι → ℝ} (hM : Pos M) (hN : Pos N) : Pos fun i j => M i j * N i j :=
  pos_iff.2 ((pos_iff.1 hM).hadamard (pos_iff.1 hN))

theorem Pos.add {M N : ι → ι → ℝ} (hM : Pos M) (hN : Pos N) : Pos fun i j => M i j + N i j :=
  ⟨fun i j => by simp only [hM.1 i j, hN.1 i j], fun c => by
    simp only [mul_add, sum_add_distrib]; exact add_nonneg (hM.2 c) (hN.2 c)⟩

theorem Pos.congr {M N : ι → ι → ℝ} (hM : Pos M) (h : ∀ i j, N i j = M i j) : Pos N := by
  rwa [show N = M from funext fun i => funext (h i)]

theorem pos_zero : Pos fun _ _ : ι => (0 : ℝ) := ⟨fun _ _ => rfl, fun c => by simp⟩

theorem pos_one : Pos fun _ _ : ι => (1 : ℝ) :=
  ⟨fun _ _ => rfl, fun c => by simp only [mul_one, ← sum_mul_sum]; exact mul_self_nonneg _⟩

theorem Pos.sum {κ : Type} (s : Finset κ) {M : κ → ι → ι → ℝ} (h : ∀ k, Pos (M k)) : Pos fun i j => ∑ k ∈ s, M k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pos_zero
  | insert k s hk ih => exact ((h k).add ih).congr fun i j => sum_insert hk

theorem Pos.pow {M : ι → ι → ℝ} (hM : Pos M) : ∀ k : ℕ, Pos fun i j => M i j ^ k
  | 0 => pos_one.congr fun _ _ => pow_zero _
  | k + 1 => ((hM.pow k).mul hM).congr fun _ _ => pow_succ _ _

theorem Pos.div {M : ι → ι → ℝ} (hM : Pos M) {a : ℝ} (ha : 0 ≤ a) : Pos fun i j => M i j / a :=
  ⟨fun i j => by simp only [hM.1 i j], fun c => by
    simp only [← mul_div_assoc, ← sum_div]; exact div_nonneg (hM.2 c) ha⟩

theorem Pos.hasSum {M : ℕ → ι → ι → ℝ} {N : ι → ι → ℝ} (h : ∀ k, Pos (M k)) (hs : ∀ i j, HasSum (fun k => M k i j) (N i j)) :
    Pos N :=
  ⟨fun i j => (hs i j).unique (by simpa only [fun k => (h k).1 i j] using hs j i), fun c =>
    (hasSum_sum fun i _ => hasSum_sum fun j _ => (hs i j).mul_left (c i * c j)).nonneg fun k => (h k).2 c⟩

theorem hasSum_exp (x : ℝ) : HasSum (fun k : ℕ => x ^ k / k.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem Pos.exp {M : ι → ι → ℝ} (hM : Pos M) : Pos fun i j => exp (M i j) :=
  Pos.hasSum (fun k => (hM.pow k).div (Nat.cast_nonneg _)) fun _ _ => hasSum_exp _

/-- The difference `w^k - (w - y)^k` of powers. -/
theorem pos_pow_sub {w y : ι → ι → ℝ} (hw : Pos w) (hy : Pos y) (hd : Pos fun i j => w i j - y i j) :
    ∀ k : ℕ, Pos fun i j => w i j ^ k - (w i j - y i j) ^ k
  | 0 => pos_zero.congr fun _ _ => by simp
  | k + 1 => ((hy.mul (hw.pow k)).add (hd.mul (pos_pow_sub hw hy hd k))).congr fun _ _ => by ring

/-- If the `y h` lie under `w` and sum to at least `lam w`, the same holds after the exponential. -/
theorem pos_exp_gap {T : ℕ} {u w : ι → ι → ℝ} {y : Fin T → ι → ι → ℝ} {lam : ℝ} (hu : Pos u) (hw : Pos w)
    (hy : ∀ h, Pos (y h)) (hd : ∀ h, Pos fun i j => w i j - y h i j) (hs : Pos fun i j => ∑ h, y h i j - lam * w i j) :
    Pos fun i j => ∑ h, (exp (u i j + w i j) - exp (u i j + w i j - y h i j)) -
      lam * (exp (u i j + w i j) - exp (u i j)) := by
  have key : Pos fun i j => ∑ h, (exp (w i j) - exp (w i j - y h i j)) - lam * (exp (w i j) - exp 0) := by
    refine Pos.hasSum (M := fun k i j => (∑ h, (w i j ^ k - (w i j - y h i j) ^ k) - lam * (w i j ^ k - 0 ^ k)) / k.factorial)
      (fun k => Pos.div ?_ (Nat.cast_nonneg _)) fun i j => ?_
    · rcases k with _ | k
      · exact pos_zero.congr fun _ _ => by simp
      · refine ((hs.mul (hw.pow k)).add (Pos.sum univ fun h => (hd h).mul (pos_pow_sub hw (hy h) (hd h) k))).congr
          fun i j => ?_
        rw [sub_mul, sum_mul, sub_add_eq_add_sub, ← sum_add_distrib, zero_pow k.succ_ne_zero]
        congr 1
        · exact sum_congr rfl fun h _ => by ring
        · ring
    · simpa only [sub_div, sum_div, mul_div_assoc] using
        (hasSum_sum fun h (_ : h ∈ univ) => (hasSum_exp (w i j)).sub (hasSum_exp (w i j - y h i j))).sub
          (((hasSum_exp (w i j)).sub (hasSum_exp 0)).mul_left lam)
  refine (hu.exp.mul key).congr fun i j => ?_
  simp only [mul_sub, mul_sum, add_sub_assoc, exp_add, exp_zero, mul_one]
  ring

variable {α : Type} [Fintype α]

/-- The products of the projections of some points. -/
def seen (U : Submodule ℝ (Euc α)) (a : ι → Euc α) (i j : ι) : ℝ := ⟪U.starProjection (a i), U.starProjection (a j)⟫_ℝ

theorem seen_form (U : Submodule ℝ (Euc α)) (a : ι → Euc α) (c : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * seen U a i j = ‖U.starProjection (∑ i, c i • a i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, seen, mul_assoc]

omit [Fintype ι] in
theorem seen_symm (U : Submodule ℝ (Euc α)) (a : ι → Euc α) (i j : ι) : seen U a i j = seen U a j i := real_inner_comm _ _

theorem pos_seen (U : Submodule ℝ (Euc α)) (a : ι → Euc α) : Pos (seen U a) :=
  ⟨seen_symm U a, fun c => by rw [seen_form]; positivity⟩

theorem inner_proj (U : Submodule ℝ (Euc α)) (a b : Euc α) :
    ⟪U.starProjection a, U.starProjection b⟫_ℝ = ⟪a, U.starProjection b⟫_ℝ := by
  rw [U.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem b)]

omit [Fintype ι] in
theorem seen_add (U : Submodule ℝ (Euc α)) (a : ι → Euc α) (i j : ι) : seen Uᗮ a i j + seen U a i j = ⟪a i, a j⟫_ℝ := by
  rw [seen, seen, inner_proj, inner_proj, ← inner_add_right, Submodule.starProjection_orthogonal_val, sub_add_cancel]

/-- The kernel of the gap at finitely many points. -/
theorem pos_kernel {T : ℕ} {U : Fin T → Submodule ℝ (Euc α)} {W : Submodule ℝ (Euc α)} {lam : ℝ} (hU : ∀ h, U h ≤ W)
    (hf : ∀ x, lam * ‖W.starProjection x‖ ^ 2 ≤ ∑ h, ‖(U h).starProjection x‖ ^ 2) (a : ι → Euc α) :
    Pos fun i j => ∑ h, (exp ⟪a i, a j⟫_ℝ - exp (seen (U h)ᗮ a i j)) - lam * (exp ⟪a i, a j⟫_ℝ - exp (seen Wᗮ a i j)) := by
  refine (pos_exp_gap (lam := lam) (pos_seen Wᗮ a) (pos_seen W a) (fun h => pos_seen (U h) a) (fun h => ⟨fun i j => ?_, fun c => ?_⟩)
    ⟨fun i j => ?_, fun c => ?_⟩).congr fun i j => ?_
  · simp only [seen_symm _ a i j]
  · simp only [mul_sub, sum_sub_distrib, seen_form, sub_nonneg]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← Submodule.starProjection_comp_starProjection_of_le (hU h)]
    exact (U h).norm_starProjection_apply_le _
  · simp only [seen_symm _ a i j]
  · have e : ∑ i, ∑ j, c i * c j * (∑ h, seen (U h) a i j - lam * seen W a i j) =
        ∑ h, ∑ i, ∑ j, c i * c j * seen (U h) a i j - lam * ∑ i, ∑ j, c i * c j * seen W a i j := by
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      · rw [sum_comm (s := (univ : Finset (Fin T)))]
        exact sum_congr rfl fun i _ => sum_comm
      · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]; simp only [seen_form, sub_nonneg]; exact hf _
  · simp only [seen_add W a i j, fun h => eq_sub_of_add_eq (seen_add (U h) a i j)]

end LowerBounds.Reject.Masked.Gap
