import LowerBounds.Looks.Proof.JohnsonScalar
import LowerBounds.Looks.Proof.JohnsonDim
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Hermitian
/-! # The spectrum, and the form of an invariant matrix at a certificate -/
noncomputable section
namespace LowerBounds.Looks
open Finset Module Matrix
open scoped InnerProductSpace

variable {N T : ℕ}

theorem adj_symm (N k : ℕ) : (toEuclideanLin (apart N k 1)).IsSymmetric :=
  isSymmetric_toEuclideanLin_iff.2 (by ext U U'; simpa using (invariant_apart 1).symm U' U)

theorem theta_inj (hT : 1 ≤ T) (hN : T ≤ N) : Set.InjOn (theta N T) (orders N T) := fun j hj j' hj' e => by
  have a := Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hj))
  have b := Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hj'))
  have c : ((j + j' : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : j + j' ≤ N)
  have d : ((j : ℝ) - j') * (N + 1 - j - j') = 0 := by simp only [theta] at e; linarith
  push_cast at c
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 d).resolve_right (by linarith))

theorem inner_spaces (hT : 1 ≤ T) (hN : T ≤ N) {j j' : ℕ} (hj : j ∈ orders N T) (hj' : j' ∈ orders N T) (ne : j ≠ j')
    {v w : Vec N T} (hv : v ∈ space N T j) (hw : w ∈ space N T j') : ⟪v, w⟫_ℝ = 0 :=
  (adj_symm N (T - 1)).orthogonalFamily_eigenspaces (fun e => ne (theta_inj hT hN hj hj' e)) ⟨v, hv⟩ ⟨w, hw⟩

theorem dim_nonneg (hT : 1 ≤ T) (hN : T ≤ N) {j : ℕ} (hj : j ∈ orders N T) : 0 ≤ dim N j := by
  have a := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [dim, sub_nonneg]
  split_ifs with h
  · exact_mod_cast Nat.zero_le _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by omega)

theorem sum_dim (hT : 1 ≤ T) (hN : T ≤ N) : ∑ j ∈ orders N T, dim N j = N.choose (T - 1) := by
  have a : ∀ D, ∑ j ∈ range (D + 1), dim N j = N.choose D := fun D => by
    induction D with
    | zero => simp [dim]
    | succ D ih => rw [sum_range_succ, ih]; simp [dim]
  rw [orders, a]
  rcases le_total (T - 1) (N - T + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.choose_symm_of_eq_add (by omega : N = N - T + 1 + (T - 1))]

/-- The eigenvalues of the graph, with their multiplicities. -/
def values (N T : ℕ) : Fin (finrank ℝ (Vec N T)) → ℝ := (adj_symm N (T - 1)).eigenvalues rfl

theorem card_values (j : ℕ) : #{i | values N T i = theta N T j} = finrank ℝ (space N T j) :=
  (adj_symm N (T - 1)).card_filter_eigenvalues_eq rfl (theta N T j)

theorem sum_cells (hT : 1 ≤ T) (hN : T ≤ N) (c : ℝ → ℝ) :
    ∑ i ∈ (orders N T).biUnion fun j => {i | values N T i = theta N T j}, c (values N T i) =
      ∑ j ∈ orders N T, finrank ℝ (space N T j) * c (theta N T j) := by
  rw [sum_biUnion fun j hj j' hj' ne => disjoint_filter.2 fun i _ e e' => ne (theta_inj hT hN hj hj' (e.symm.trans e'))]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_values, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem spectrum_holds : ClaimSpectrum := fun N T hT hN => by
  have a := sum_cells hT hN fun _ => 1
  have n : (finrank ℝ (Vec N T) : ℝ) = ∑ j ∈ orders N T, dim N j := by
    rw [sum_dim hT hN, finrank_euclideanSpace, card_sets]
  have le := sum_le_sum fun j hj => dim_le hT hN (j := j) hj
  have b := card_le_univ ((orders N T).biUnion fun j => {i | values N T i = theta N T j})
  simp only [sum_const, nsmul_eq_mul, mul_one] at a
  rw [Fintype.card_fin] at b
  have b' : (#((orders N T).biUnion fun j => {i | values N T i = theta N T j}) : ℝ) ≤ finrank ℝ (Vec N T) := by exact_mod_cast b
  refine ⟨fun j hj => ((sum_eq_sum_iff_of_le fun j hj => dim_le hT hN (j := j) hj).1 (by linarith) j hj).symm, ?_⟩
  have all : ((orders N T).biUnion fun j => {i | values N T i = theta N T j}) = univ := by
    refine eq_univ_of_card _ (le_antisymm (card_le_univ _) ?_)
    rw [Fintype.card_fin]
    exact_mod_cast (by linarith : (finrank ℝ (Vec N T) : ℝ) ≤ #((orders N T).biUnion fun j => {i | values N T i = theta N T j}))
  refine (Submodule.eq_top_iff_forall_basis_mem ((adj_symm N (T - 1)).eigenvectorBasis rfl).toBasis).2 fun i => ?_
  obtain ⟨j, hj, e⟩ := mem_biUnion.1 (all ▸ mem_univ i)
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
  rw [space_eq, ← (mem_filter.1 e).2]
  exact ((adj_symm N (T - 1)).hasEigenvector_eigenvectorBasis rfl i).1

theorem inner_form {k : ℕ} (M : Sets N k → Sets N k → ℝ) (v : EuclideanSpace ℝ (Sets N k)) :
    ⟪v, toEuclideanLin (of M) v⟫_ℝ = ∑ U, ∑ U', v U * M U U' * v U' := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun U _ => ?_
  simp only [toLpLin_apply, mulVec, dotProduct, of_apply, RCLike.inner_apply, conj_trivial, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- At the vector of a certificate, the form of an invariant semidefinite matrix is at most the mean of its diagonal. -/
theorem form_le (hT : 1 ≤ T) (hN : T ≤ N) (M : Sets N (T - 1) → Sets N (T - 1) → ℝ)
    (psd : ∀ x : Sets N (T - 1) → ℝ, 0 ≤ ∑ U, ∑ U', x U * M U U' * x U')
    (inv : ∀ (σ : Equiv.Perm (Fin N)) U U', M (σ • U) (σ • U') = M U U') {u : ℕ → Vec N T} (hu : Certificate N T u) :
    ∑ U, ∑ U', dual u U * M U U' * dual u U' ≤ (∑ U, M U U) / N.choose (T - 1) := by
  have ex : ∀ θ : ℝ, ∃ c : ℝ, 0 ≤ c ∧ ∀ v : Vec N T, toEuclideanLin (apart N (T - 1) 1) v = θ • v →
      toEuclideanLin (of M) v = c • v := fun θ => by
    obtain ⟨c, hc⟩ := Invariant.scalar (M := of M) inv θ
    have h : ∀ v : Vec N T, toEuclideanLin (apart N (T - 1) 1) v = θ • v → toEuclideanLin (of M) v = c • v := fun v hv =>
      (WithLp.ofLp_injective 2) (hc v.ofLp (congrArg WithLp.ofLp hv))
    refine ⟨max c 0, le_max_right _ _, fun v hv => ?_⟩
    by_cases z : v = 0
    · simp [z]
    have p := psd v
    rw [← inner_form, h v hv, inner_smul_right, real_inner_self_eq_norm_sq] at p
    rw [h v hv, max_eq_left (nonneg_of_mul_nonneg_left p (by positivity))]
  choose c c0 hc using ex
  have pos : (0 : ℝ) < N.choose (T - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have tr : ∑ U, M U U = ∑ i, c (values N T i) := by
    have a := LinearMap.trace_eq_sum_inner (toEuclideanLin (of M)) (EuclideanSpace.basisFun (Sets N (T - 1)) ℝ)
    have b := LinearMap.trace_eq_sum_inner (toEuclideanLin (of M)) ((adj_symm N (T - 1)).eigenvectorBasis rfl)
    rw [a] at b
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (b.trans (sum_congr rfl fun i _ => ?_))
    · simp [inner_form]
    · rw [hc _ _ ((adj_symm N (T - 1)).apply_eigenvectorBasis rfl i), inner_smul_right, real_inner_self_eq_norm_sq,
        OrthonormalBasis.norm_eq_one]
      simp [values]
  have le : ∑ j ∈ orders N T, dim N j * c (theta N T j) ≤ ∑ U, M U U := by
    rw [tr]
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (dim_le hT hN hj) (c0 _)).trans ?_
    rw [← sum_cells hT hN]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => c0 _
  refine le_trans ?_ (div_le_div_of_nonneg_right le pos.le)
  rw [← inner_form, dual, map_sum, sum_inner, sum_div]
  refine sum_le_sum fun j hj => ?_
  have act : ∀ j ∈ orders N T, toEuclideanLin (of M) (u j) = c (theta N T j) • u j := fun j hj =>
    hc _ _ (Module.End.mem_eigenspace_iff.1 (hu j hj).1)
  rw [inner_sum, sum_eq_single_of_mem j hj fun j' hj' ne => by
    rw [map_smul, act j' hj', inner_smul_left, inner_smul_right, inner_smul_right,
      inner_spaces hT hN hj hj' ne.symm (hu j hj).1 (hu j' hj').1]; simp]
  rw [map_smul, act j hj, inner_smul_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial,
    ← mul_assoc, Real.mul_self_sqrt (div_nonneg (dim_nonneg hT hN hj) pos.le), mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (c0 _) ?_) (div_nonneg (dim_nonneg hT hN hj) pos.le)
  exact pow_le_one₀ (norm_nonneg _) (hu j hj).2

end LowerBounds.Looks
