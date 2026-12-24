import Glaze.Proof.Spectrum
import Glaze.Proof.LatentLaw

/-! # What the key check gives -/
noncomputable section
namespace Glaze.Proof
open Finset Real Glaze Matrix
open scoped RealInnerProductSpace

variable {r : ℕ} (R : Checked r)

lemma sum_places (f : Fin r → Fin 256 → ℝ) : ∑ i : Fin (r * 256), f i.divNat i.modNat = ∑ p, ∑ k, f p k := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv.symm fun q : Fin r × Fin 256 => f q.1 q.2

lemma matrix_mulVec (u : Elt) (i : Fin (r * 256)) : (R.matrix *ᵥ u) i = (times (R.poly i.divNat) *ᵥ u) i.modNat := rfl

/-- `‖u x‖²` in the norm of `Σ₀⁻¹` is the mean of `Γ |u|²` over the roots. -/
lemma weighted (u : Elt) :
    ∑ i, (R.matrix *ᵥ u) i ^ 2 / R.dev i.divNat ^ 2 = avg fun j => R.load j * ‖value u j‖ ^ 2 := by
  simp only [matrix_mulVec]
  rw [sum_places fun p k => (times (R.poly p) *ᵥ u) k ^ 2 / R.dev p ^ 2]
  simp only [← Finset.sum_div, sq_times]
  unfold avg Checked.load
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

variable {R} {τ A D₀ : ℝ}

lemma sq_kappa (hp : R.Passes τ A D₀) (u : Elt) :
    ∑ k, (times R.kappa *ᵥ u) k ^ 2 = avg fun j => R.kappaSq j * ‖value u j‖ ^ 2 := by
  rw [sq_times]
  simp only [norm_sq_value hp.1, Checked.kappaSq]

lemma kappaSq_pos (hp : R.Passes τ A D₀) (j : Fin 256) : 0 < R.kappaSq j :=
  pow_pos (lt_of_lt_of_le (by positivity) (hp.2.1 j)) 2

lemma isUnit_kappa (hp : R.Passes τ A D₀) : IsUnit (times R.kappa).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨u, hu, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hv : ∀ j, value u j = 0 := fun j => by
    have h1 := value_times R.kappa u j
    have h2 : value (0 : Elt) j = 0 := by simp [value]
    rw [hz, h2] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_left fun h3 => ?_
    have := kappaSq_pos hp j
    simp [Checked.kappaSq, h3] at this
  have h4 := avg_value_sq u
  simp only [hv, norm_zero, avg] at h4
  apply hu
  funext k
  have h5 : ∑ k, u k ^ 2 = 0 := by rw [← h4]; simp
  exact pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (u k)).1 h5 k
    (Finset.mem_univ k))

/-- `‖u x‖²` in the norm of `Σ₀⁻¹` is at most `(1 - ω²) ‖κ u‖²`. -/
lemma weighted_le (hr : R.InRange) (hp : R.Passes τ A D₀) (u : Elt) :
    ∑ i, (R.matrix *ᵥ u) i ^ 2 / R.dev i.divNat ^ 2 ≤ (1 - R.reserve) * ∑ k, (times R.kappa *ᵥ u) k ^ 2 := by
  rw [weighted, sq_kappa hp, ← avg_mul]
  refine avg_mono fun j => ?_
  have h1 : 0 < 1 - R.reserve := sub_pos.2 hr.2.2.1
  have h2 := (div_le_iff₀ h1).1 (hp.2.2.1 j)
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖value u j‖)
  linarith

/-- `‖Lᵀ v‖² ≤ (1 - ω²) vᵀ Σ₀ v` for `L = X κ⁻¹`. -/
lemma lift_le (hr : R.InRange) (hp : R.Passes τ A D₀) (v : Fin (r * 256) → ℝ) :
    ∑ k, ((R.matrix * (times R.kappa)⁻¹)ᵀ *ᵥ v) k ^ 2 ≤ (1 - R.reserve) * ∑ i, R.dev i.divNat ^ 2 * v i ^ 2 := by
  set w := (R.matrix * (times R.kappa)⁻¹)ᵀ *ᵥ v with hw
  set u := (times R.kappa)⁻¹ *ᵥ w with hu
  have hKu : times R.kappa *ᵥ u = w := by
    rw [hu, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_kappa hp), one_mulVec]
  have hn : ∑ k, w k ^ 2 = ∑ i, (R.dev i.divNat * v i) * ((R.matrix *ᵥ u) i / R.dev i.divNat) := by
    have e1 : ∑ k, w k ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
    have e2 : w ⬝ᵥ w = v ⬝ᵥ (R.matrix *ᵥ u) := by
      rw [hu, mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose, ← hw]
    rw [e1, e2, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hr.1 i.divNat).ne'
    field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin (r * 256) => R.dev i.divNat * v i)
    (fun i => (R.matrix *ᵥ u) i / R.dev i.divNat)
  rw [← hn] at hcs
  simp only [mul_pow, div_pow] at hcs
  have hw2 := weighted_le hr hp u
  rw [hKu] at hw2
  have h0 : 0 ≤ ∑ k, w k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hS : 0 ≤ ∑ i : Fin (r * 256), R.dev i.divNat ^ 2 * v i ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have h1 : 0 < 1 - R.reserve := sub_pos.2 hr.2.2.1
  generalize ∑ k, w k ^ 2 = n at *
  generalize ∑ i : Fin (r * 256), R.dev i.divNat ^ 2 * v i ^ 2 = S at *
  generalize ∑ i : Fin (r * 256), (R.matrix *ᵥ u) i ^ 2 / R.dev i.divNat ^ 2 = W at *
  rcases h0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have h3 : n * n ≤ ((1 - R.reserve) * S) * n := by nlinarith [mul_le_mul_of_nonneg_left hw2 hS]
    exact le_of_mul_le_mul_right h3 h

/-- A diagonal matrix less `L Lᵀ` is positive semidefinite once its form bounds `‖Lᵀ v‖²`. -/
lemma psd_of_le {d m : ℕ} (w : Fin d → ℝ) (L : Matrix (Fin d) (Fin m) ℝ)
    (h : ∀ v : Fin d → ℝ, ∑ k, (Lᵀ *ᵥ v) k ^ 2 ≤ ∑ i, w i * v i ^ 2) : (Matrix.diagonal w - L * Lᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · refine Matrix.IsHermitian.sub (Matrix.isHermitian_diagonal _) ?_
    simpa using Matrix.isHermitian_mul_conjTranspose_self L
  · rw [star_trivial, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec v L, ← mulVec_transpose,
      sub_nonneg]
    have e1 : (Lᵀ *ᵥ v) ⬝ᵥ (Lᵀ *ᵥ v) = ∑ k, (Lᵀ *ᵥ v) k ^ 2 := by simp [dotProduct, sq]
    have e2 : v ⬝ᵥ (Matrix.diagonal w *ᵥ v) = ∑ i, w i * v i ^ 2 := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    exact h v

lemma psd_cov (hr : R.InRange) (hp : R.Passes τ A D₀) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ R.reserve) :
    ((Matrix.diagonal fun i : Fin (r * 256) => R.dev i.divNat ^ 2 + a) -
      R.matrix * (times R.kappa)⁻¹ * (R.matrix * (times R.kappa)⁻¹)ᵀ - b • R.cov₀).PosSemidef := by
  have e : (Matrix.diagonal fun i : Fin (r * 256) => R.dev i.divNat ^ 2 + a) -
      R.matrix * (times R.kappa)⁻¹ * (R.matrix * (times R.kappa)⁻¹)ᵀ - b • R.cov₀ =
      (Matrix.diagonal fun i : Fin (r * 256) => (1 - b) * R.dev i.divNat ^ 2 + a) -
      R.matrix * (times R.kappa)⁻¹ * (R.matrix * (times R.kappa)⁻¹)ᵀ := by
    rw [sub_right_comm]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp [Checked.cov₀]; ring
    · simp [Checked.cov₀, Matrix.diagonal_apply_ne _ h]
  rw [e]
  refine psd_of_le _ _ fun v => (lift_le hr hp v).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ (R.reserve - b) * (R.dev i.divNat ^ 2 * v i ^ 2) := mul_nonneg (sub_nonneg.2 hb) (by positivity)
  have h2 : 0 ≤ a * v i ^ 2 := by positivity
  nlinarith

lemma cov_pos (hr : R.InRange) (i : Fin (r * 256)) : 0 < R.dev i.divNat ^ 2 + R.round ^ 2 := by
  have := hr.1 i.divNat
  positivity

lemma cov_inv (hr : R.InRange) : R.cov⁻¹ = Matrix.diagonal fun i => (R.dev i.divNat ^ 2 + R.round ^ 2)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Checked.cov, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (cov_pos hr i).ne'

/-- `‖κ c‖²`, as a sum over coefficients. -/
lemma norm_kc_sq (c : Elt) : ‖(R.party c).kc‖ ^ 2 = ∑ k, (times R.kappa *ᵥ c) k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]; rfl

/-- `‖c x‖²_Σ`, as a sum over coefficients. -/
lemma shiftSq_eq (hr : R.InRange) (c : Elt) :
    (R.party c).shiftSq = ∑ i, (R.matrix *ᵥ c) i ^ 2 / (R.dev i.divNat ^ 2 + R.round ^ 2) := by
  rw [Party.shiftSq, inner_vec, toEuclideanLin_vec, show (R.party c).cov = R.cov from rfl, cov_inv hr, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, show WithLp.ofLp (R.party c).shift = R.matrix *ᵥ c from rfl]
  ring

theorem keyCheck : KeyCheck := by
  intro r R τ A D₀ c hr hp hc
  have hl : (R.party c).lift = R.matrix * (times R.kappa)⁻¹ := rfl
  refine ⟨⟨?_, isUnit_kappa hp, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Matrix.PosDef.diagonal (cov_pos hr)
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr.2.2.2 two_ne_zero).1 ?_
    rw [norm_kc_sq, sq_kappa hp]
    exact (avg_admissible hc _).trans hp.2.2.2.1
  · have h := psd_cov hr hp (R.round ^ 2) 0 (sq_nonneg _) hr.2.1
    rw [zero_smul, sub_zero] at h
    exact h
  · rw [shiftSq_eq hr]
    refine le_trans ?_ ((avg_admissible hc _).trans hp.2.2.2.2)
    rw [← weighted]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hr.1 i.divNat
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  · rw [hl, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, times_transpose hp.1]
    simp only [Matrix.mul_assoc]
  · simpa [hl, Checked.cov₀] using psd_cov hr hp 0 R.reserve le_rfl le_rfl
  · exact psd_cov hr hp (R.round ^ 2) R.reserve (sq_nonneg _) le_rfl

theorem checkedDither : CheckedDither := by
  intro r R τ A D₀ c Ω _ pr _ g n hr hp hc hD hg hn hind hlg hln
  obtain ⟨h1, h2, -⟩ := keyCheck r R τ A D₀ c hr hp hc
  exact ditherLink _ _ (R.party c) D₀ Ω pr g n h1 hD h2 hg hn hind hlg hln

end Glaze.Proof
