import Ml87.Glaze.Common.Tools.GaussMeasure
import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Flurry.Proof.HintStep` and of single lemmas from `Common.Tools`, `Common.HintMlwe` and `Flurry.Proof`, which read no constant of a format.
/-! # Normal vectors, and products at the roots of `X^256 + 1` -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Challenge
open Finset Matrix Complex
/-- c(ζ) = ∑ c_k ζ^k. -/
noncomputable def evalAt (c : Fin 256 → ℤ) (ζ : ℂ) : ℂ := ∑ k : Fin 256, (c k : ℂ) * ζ ^ (k : ℕ)
/-- |c(ζ)|², one eigenvalue of CᵀC. -/
noncomputable def spec (c : Fin 256 → ℤ) (ζ : ℂ) : ℝ := ‖evalAt c ζ‖ ^ 2
/-- ω = exp(πi/256), a primitive 512th root of unity. -/
def om : ℂ := Complex.exp (Real.pi * I / 256)
/-- The root ζ_j = ω^(2j+1) of X^256 + 1. -/
def zeta (j : Fin 256) : ℂ := om ^ (2 * (j : ℕ) + 1)
/-- The values of a real polynomial at the 256 roots. -/
def ev (v : Fin 256 → ℝ) (j : Fin 256) : ℂ := ∑ k : Fin 256, (v k : ℂ) * zeta j ^ (k : ℕ)
/-- The negacyclic product c v. -/
def conv (c : Fin 256 → ℤ) (v : Fin 256 → ℝ) (a : Fin 256) : ℝ :=
  ∑ e : Fin 256, (if e ≤ a then (c (a - e) : ℝ) else -(c (a - e) : ℝ)) * v e

theorem om_pow_256 : om ^ 256 = -1 := by
  rw [om, ← Complex.exp_nat_mul]
  have : ((256 : ℕ) : ℂ) * (Real.pi * I / 256) = Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

theorem om_pow_512 : om ^ 512 = 1 := by
  rw [show 512 = 256 * 2 by rfl, pow_mul, om_pow_256]; norm_num

theorem om_sq_prim : IsPrimitiveRoot (om ^ 2) 256 := by
  have h := Complex.isPrimitiveRoot_exp 256 (by norm_num)
  have e : om ^ 2 = Complex.exp (2 * Real.pi * I / (256 : ℕ)) := by
    rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]; exact h

theorem zeta_pow_256 (j : Fin 256) : zeta j ^ 256 = -1 := by
  rw [zeta, ← pow_mul, mul_comm, pow_mul, om_pow_256, Odd.neg_one_pow ⟨j, rfl⟩]

theorem norm_om : ‖om‖ = 1 := by
  rw [om, Complex.norm_exp]
  simp [Complex.mul_re]

theorem conj_om : (starRingEnd ℂ) om = om ^ 511 := by
  have h1 : (starRingEnd ℂ) om * om = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; norm_num
  have h2 : om ^ 511 * om = 1 := by rw [← pow_succ, om_pow_512]
  exact mul_right_cancel₀ (by intro h; rw [h] at h2; simp at h2) (h1.trans h2.symm)

/-- The orthogonality of the 256 roots. -/
theorem sum_zeta (k l : Fin 256) :
    ∑ j : Fin 256, zeta j ^ (k : ℕ) * (starRingEnd ℂ) (zeta j) ^ (l : ℕ) = if k = l then 256 else 0 := by
  have hterm : ∀ j : Fin 256, zeta j ^ (k : ℕ) * (starRingEnd ℂ) (zeta j) ^ (l : ℕ) =
      om ^ ((k : ℕ) + 511 * l) * ((om ^ 2) ^ ((k : ℕ) + 511 * l)) ^ (j : ℕ) := by
    intro j
    rw [zeta, map_pow, conj_om]
    simp only [← pow_mul, ← pow_add]
    congr 1; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((om ^ 2) ^ ((k : ℕ) + 511 * l)) ^ j) 256]
  split_ifs with hkl
  · subst hkl
    have h1 : (om ^ 2) ^ ((k : ℕ) + 511 * k) = 1 := by
      rw [← pow_mul, show 2 * ((k : ℕ) + 511 * k) = 512 * (2 * k) by ring, pow_mul, om_pow_512, one_pow]
    have h2 : om ^ ((k : ℕ) + 511 * k) = 1 := by
      rw [show (k : ℕ) + 511 * k = 512 * k by ring, pow_mul, om_pow_512, one_pow]
    simp [h1, h2]
  · have hx : (om ^ 2) ^ ((k : ℕ) + 511 * l) ≠ 1 := by
      rw [Ne, om_sq_prim.pow_eq_one_iff_dvd]
      intro hd; apply hkl; ext; have := k.isLt; have := l.isLt; omega
    rw [geom_sum_eq hx, ← pow_mul, mul_comm ((k : ℕ) + 511 * l), pow_mul, om_sq_prim.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

theorem parseval (v : Fin 256 → ℝ) : ∑ j, ‖ev v j‖ ^ 2 = 256 * ∑ k, v k ^ 2 := by
  have hc : ∀ j, ((‖ev v j‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, ((v k * v l : ℝ) : ℂ) *
      (zeta j ^ (k : ℕ) * (starRingEnd ℂ) (zeta j) ^ (l : ℕ)) := by
    intro j
    push_cast
    rw [← Complex.mul_conj', ev, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_pow]; ring
  have h : ((∑ j, ‖ev v j‖ ^ 2 : ℝ) : ℂ) = ((256 * ∑ k, v k ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Fin 256) (s := Finset.univ) (t := Finset.univ)
      (f := fun j l => ((v _ * v l : ℝ) : ℂ) * _)]
    simp_rw [← Finset.mul_sum, sum_zeta]
    simp [Finset.mul_sum, pow_two, mul_comm]
  exact_mod_cast h

theorem sum_shift (c : Fin 256 → ℤ) (j e : Fin 256) :
    ∑ a : Fin 256, (((if e ≤ a then (c (a - e) : ℝ) else -(c (a - e) : ℝ)) : ℝ) : ℂ) * zeta j ^ (a : ℕ) =
      zeta j ^ (e : ℕ) * evalAt c (zeta j) := by
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, evalAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hv : ((t + e : Fin 256) : ℕ) = ((t : ℕ) + e) % 256 := Fin.val_add t e
  have ht := t.isLt; have he := e.isLt
  by_cases h : (t : ℕ) + e < 256
  · have hle : e ≤ t + e := by rw [Fin.le_def, hv, Nat.mod_eq_of_lt h]; omega
    rw [if_pos hle, hv, Nat.mod_eq_of_lt h, pow_add]; push_cast; ring
  · have hle : ¬ e ≤ t + e := by rw [Fin.le_def, hv]; omega
    have hw : ((t : ℕ) + e) % 256 + 256 = (t : ℕ) + e := by omega
    have hz : zeta j ^ ((t : ℕ) + e) = - zeta j ^ (((t : ℕ) + e) % 256) := by
      conv_lhs => rw [← hw]
      rw [pow_add, zeta_pow_256]; ring
    rw [if_neg hle, hv, show zeta j ^ (e : ℕ) * ((c t : ℂ) * zeta j ^ (t : ℕ)) =
      (c t : ℂ) * zeta j ^ ((t : ℕ) + e) by rw [pow_add]; ring, hz]
    push_cast; ring

theorem ev_conv (c : Fin 256 → ℤ) (v : Fin 256 → ℝ) (j : Fin 256) :
    ev (conv c v) j = evalAt c (zeta j) * ev v j := by
  simp only [ev, conv]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ e : Fin 256, ∑ a : Fin 256, (((if e ≤ a then (c (a - e) : ℝ) else -(c (a - e) : ℝ)) : ℝ) : ℂ) *
      (v e : ℂ) * zeta j ^ (a : ℕ) = (v e : ℂ) * (zeta j ^ (e : ℕ) * evalAt c (zeta j)) := by
    intro e
    rw [← sum_shift c j e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl fun e _ => by exact_mod_cast this e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring
end Common.Challenge

open MeasureTheory ProbabilityTheory Matrix Real Classical Function
open scoped ENNReal NNReal InnerProductSpace MatrixOrder
namespace Common.Gauss
/-- `ℝ^ι` with the Euclidean norm. -/
abbrev E (ι : Type) := EuclideanSpace ℝ ι
/-- The continuous Gaussian with mean `μ` and covariance matrix `S`. -/
noncomputable abbrev N {ι : Type} [Fintype ι] [DecidableEq ι] (μ : E ι) (S : Matrix ι ι ℝ) :
    Measure (E ι) := multivariateGaussian μ S
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
lemma posSemidef_diag_sq (s : ι → ℝ) : (diagonal fun i => s i ^ 2).PosSemidef :=
  PosSemidef.diagonal fun i => sq_nonneg (s i)
/-- A diagonal covariance gives independent coordinates. -/
theorem N_diag_eq_map (μ : E ι) (s : ι → ℝ) :
    N μ (diagonal fun i => s i ^ 2) = (Gd μ.ofLp s).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun (E := E ι)
  ext t
  rw [charFun_multivariateGaussian (posSemidef_diag_sq s)]
  unfold Gd
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have h : ∀ i, ((sq0 (s i) : ℝ≥0) : ℝ) = s i ^ 2 := fun i => rfl
  simp only [h, PiLp.inner_apply, dotProduct, mulVec_diagonal, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_mul, Finset.sum_div, RCLike.inner_apply, conj_trivial]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
/-- `phi s (x - μ)` is the density of `N μ (diag s²)`. -/
theorem N_diag_eq_withDensity (μ : E ι) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    N μ (diagonal fun i => s i ^ 2) =
      volume.withDensity fun x : E ι => ENNReal.ofReal (phi s (x - μ).ofLp) := by
  rw [N_diag_eq_map, Gd_eq_withDensity _ hs]
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi s (x - μ).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
  have hm' : Measurable fun x : ι → ℝ => ENNReal.ofReal (phi s (x - μ.ofLp)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hm hg,
    lintegral_withDensity_eq_lintegral_mul _ hm' (by fun_prop),
    ← (PiLp.volume_preserving_toLp ι).lintegral_comp (hm.mul hg)]
  rfl
/-- A multivariate Gaussian is an image of the standard one. -/
theorem lintegral_N (μ : E ι) (S : Matrix ι ι ℝ) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂N μ S = ∫⁻ x, F (μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) ∂stdGaussian (E ι) := by
  unfold N multivariateGaussian
  rw [lintegral_map hF (by fun_prop)]
/-- The inner product of `C y` with `t` is that of `y` with `Cᵀ t`. -/
lemma inner_mulVec (C : Matrix ι κ ℝ) (y : κ → ℝ) (t : E ι) :
    ⟪(WithLp.toLp 2 (C *ᵥ y) : E ι), t⟫_ℝ = ⟪(WithLp.toLp 2 y : E κ), WithLp.toLp 2 (Cᵀ *ᵥ t.ofLp)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct, transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring
lemma fpe_div {m : ℕ} (p : Fin m) (r : Fin 256) : (finProdFinEquiv (p, r)).divNat = p := by
  have h := finProdFinEquiv.symm_apply_apply (p, r)
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.fst h
lemma fpe_mod {m : ℕ} (p : Fin m) (r : Fin 256) : (finProdFinEquiv (p, r)).modNat = r := by
  have h := finProdFinEquiv.symm_apply_apply (p, r)
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.snd h
lemma sum_fpe {m : ℕ} (f : Fin (m * 256) → ℝ) : ∑ a, f a = ∑ p : Fin m, ∑ r : Fin 256, f (finProdFinEquiv (p, r)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
theorem each_gauss_pos {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (x : Fin m → ℤ) : 0 < each m (fun i => gauss (s i) (u i)) x := by
  rw [each_eq]; exact CanonicallyOrderedAdd.prod_pos.2 fun i _ => gauss_pos (hs i) ..
end Common.Gauss

namespace Flurry
open Common
/-- The matrix of `v ↦ c v` on `n` polynomials. -/
def times (n : ℕ) (c : Fin 256 → ℤ) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ :=
  .of fun i k => scale c (Pi.single k 1) i
namespace Bridged
open Common.Gauss
section
open Complex
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The product of a matrix with a point. -/
abbrev app (M : Matrix κ ι ℝ) (x : E ι) : E κ := WithLp.toLp 2 (M *ᵥ x.ofLp)

lemma continuous_app (M : Matrix κ ι ℝ) : Continuous (app M) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))

lemma char_app (M : Matrix κ ι ℝ) (μ : E ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (t : E κ) :
    ∫ x, cexp (⟪app M x, t⟫_ℝ * I) ∂N μ S =
      cexp ((t.ofLp ⬝ᵥ M *ᵥ μ.ofLp : ℝ) * I - (t.ofLp ⬝ᵥ (M * S * Mᵀ) *ᵥ t.ofLp : ℝ) / 2) := by
  have h1 : ∀ x : E ι, ⟪app M x, t⟫_ℝ = ⟪x, WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp)⟫_ℝ := fun x => inner_mulVec M x.ofLp t
  simp_rw [h1]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  have a : ⟪(WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp) : E ι), μ⟫_ℝ = t.ofLp ⬝ᵥ M *ᵥ μ.ofLp := by
    rw [real_inner_comm, ← h1, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have b : (Mᵀ *ᵥ t.ofLp) ⬝ᵥ S *ᵥ (Mᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (M * S * Mᵀ) *ᵥ t.ofLp := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t.ofLp M, mulVec_transpose]
  rw [a, b]

lemma psd_conj (M : Matrix κ ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same M

/-- A linear map of two independent Gaussian points is Gaussian. -/
theorem map_two (M M' : Matrix κ ι ℝ) (μ μ' : E ι) {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef) :
    ((N μ S).prod (N μ' S')).map (fun p => app M p.1 + app M' p.2) =
      N (app M μ + app M' μ') (M * S * Mᵀ + M' * S' * M'ᵀ) := by
  have hΦ : Continuous fun p : E ι × E ι => app M p.1 + app M' p.2 :=
    ((continuous_app M).comp continuous_fst).add ((continuous_app M').comp continuous_snd)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hΦ.measurable.aemeasurable (by fun_prop)]
  have hsplit : ∀ p : E ι × E ι, cexp (⟪app M p.1 + app M' p.2, t⟫_ℝ * I) =
      cexp (⟪app M p.1, t⟫_ℝ * I) * cexp (⟪app M' p.2, t⟫_ℝ * I) := by
    intro p
    rw [inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_prod_mul (fun y : E ι => cexp (⟪app M y, t⟫_ℝ * I)) (fun x : E ι => cexp (⟪app M' x, t⟫_ℝ * I)),
    char_app M μ hS, char_app M' μ' hS', charFun_multivariateGaussian ((psd_conj M hS).add (psd_conj M' hS')),
    ← Complex.exp_add]
  congr 1
  have a : ⟪t, app M μ + app M' μ'⟫_ℝ = t.ofLp ⬝ᵥ M *ᵥ μ.ofLp + t.ofLp ⬝ᵥ M' *ᵥ μ'.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm, dotProduct_add]
  rw [a, add_mulVec, dotProduct_add]
  push_cast
  ring

lemma lintegral_shift (μ : E ι) (S : Matrix ι ι ℝ) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂N μ S = ∫⁻ u, F (μ + u) ∂N 0 S := by
  rw [lintegral_N _ _ hF, lintegral_N 0 _ (F := fun u => F (μ + u)) (hF.comp (by fun_prop))]
  simp only [zero_add]

/-- The covariance of the draw is positive semidefinite while the precision left is. -/
theorem cov_psd {b : Matrix ι ι ℝ} (hb : b.PosDef) (C : Matrix ι ι ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hb' : (b - Cᵀ * diagonal v⁻¹ * C).PosSemidef) : (diagonal v - C * b⁻¹ * Cᵀ).PosSemidef := by
  have hD : (diagonal v).PosDef := PosDef.diagonal hv
  have := hb.isUnit.invertible
  have := hD.isUnit.invertible
  have e : (diagonal v)⁻¹ = diagonal v⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hv i).ne'
  have h2 := (PosDef.fromBlocks₂₂ b Cᵀ hD).2 (by simpa [e] using hb')
  simpa using (PosDef.fromBlocks₁₁ Cᵀ (diagonal v) hb).1 h2

def halves (x : E (ι ⊕ ι)) : E ι × E ι :=
  (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i))

lemma measurable_halves : Measurable (halves (ι := ι)) := by
  unfold halves; fun_prop

lemma halves_app (A B A' B' : Matrix ι ι ℝ) (x y : E ι) :
    halves (app (fromRows A B) x + app (fromRows A' B') y) = (app A x + app A' y, app B x + app B' y) := by
  unfold halves
  refine Prod.ext ?_ ?_ <;> ext i <;> simp [fromRows_mulVec]

theorem lintegral_two (A B A' B' : Matrix ι ι ℝ) (μ μ' : E ι) {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS' : S'.PosSemidef) {F : E ι × E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (app A x + app A' y, app B x + app B' y) ∂N μ' S' ∂N μ S =
      ∫⁻ z, F (halves z) ∂N (app (fromRows A B) μ + app (fromRows A' B') μ')
        (fromRows A B * S * (fromRows A B)ᵀ + fromRows A' B' * S' * (fromRows A' B')ᵀ) := by
  have hΦ : Continuous fun p : E ι × E ι => app (fromRows A B) p.1 + app (fromRows A' B') p.2 :=
    ((continuous_app _).comp continuous_fst).add ((continuous_app _).comp continuous_snd)
  rw [← map_two _ _ _ _ hS hS', lintegral_map (f := fun z => F (halves z)) (hF.comp measurable_halves) hΦ.measurable,
    lintegral_prod (fun p : E ι × E ι => F (halves (app (fromRows A B) p.1 + app (fromRows A' B') p.2)))
      ((hF.comp measurable_halves).comp hΦ.measurable).aemeasurable]
  simp only [halves_app]

lemma rows_conj (A B S : Matrix ι ι ℝ) : fromRows A B * S * (fromRows A B)ᵀ =
    fromBlocks (A * S * Aᵀ) (A * S * Bᵀ) (B * S * Aᵀ) (B * S * Bᵀ) := by
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]

/-- For V around b s with covariance b, the draw u and the new state are distributed as independent points around C s and
around b' s. -/
theorem step {b : Matrix ι ι ℝ} (hb : b.PosDef) (C : Matrix ι ι ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hb' : (b - Cᵀ * diagonal v⁻¹ * C).PosSemidef) (s : E ι) {F : E ι × E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, ∫⁻ u, F (u, V - app (Cᵀ * diagonal v⁻¹) u) ∂N (app (C * b⁻¹) V) (diagonal v - C * b⁻¹ * Cᵀ) ∂N (app b s) b =
      ∫⁻ u, ∫⁻ V, F (u, V) ∂N (app (b - Cᵀ * diagonal v⁻¹ * C) s) (b - Cᵀ * diagonal v⁻¹ * C)
        ∂N (app C s) (diagonal v) := by
  have hcov := cov_psd hb C hv hb'
  have hD : (diagonal v).PosSemidef := (PosDef.diagonal hv).posSemidef
  set L : Matrix ι ι ℝ := diagonal v⁻¹ with hL
  set Δ : Matrix ι ι ℝ := diagonal v with hΔ
  have hu := (Matrix.isUnit_iff_isUnit_det b).1 hb.isUnit
  have e1 : b⁻¹ * b = 1 := nonsing_inv_mul _ hu
  have e2 : b * b⁻¹ = 1 := mul_nonsing_inv _ hu
  have e3 : L * Δ = 1 := by
    rw [hL, hΔ, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hv i).ne'
  have e4 : Δ * L = 1 := by
    rw [hL, hΔ, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hv i).ne'
  have tb : bᵀ = b := by simpa using hb.isHermitian.eq
  have tbi : b⁻¹ᵀ = b⁻¹ := by rw [transpose_nonsing_inv, tb]
  have tL : Lᵀ = L := diagonal_transpose _
  have c1 : ∀ X : Matrix ι ι ℝ, b⁻¹ * (b * X) = X := fun X => by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  have c2 : ∀ X : Matrix ι ι ℝ, b * (b⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have c3 : ∀ X : Matrix ι ι ℝ, L * (Δ * X) = X := fun X => by rw [← Matrix.mul_assoc, e3, Matrix.one_mul]
  have c4 : ∀ X : Matrix ι ι ℝ, Δ * (L * X) = X := fun X => by rw [← Matrix.mul_assoc, e4, Matrix.one_mul]
  have left : ∀ V, ∫⁻ u, F (u, V - app (Cᵀ * L) u) ∂N (app (C * b⁻¹) V) (Δ - C * b⁻¹ * Cᵀ) =
      ∫⁻ y, F (app (C * b⁻¹) V + app 1 y, app (1 - Cᵀ * L * (C * b⁻¹)) V + app (-(Cᵀ * L)) y)
        ∂N 0 (Δ - C * b⁻¹ * Cᵀ) := fun V => by
    rw [lintegral_shift _ _ (F := fun u => F (u, V - app (Cᵀ * L) u))
      (hF.comp (measurable_id.prodMk (measurable_const.sub (continuous_app _).measurable)))]
    refine lintegral_congr fun y => congrArg F (Prod.ext (by simp [app]) ?_)
    ext i
    simp [mulVec_add, sub_mulVec, neg_mulVec, mulVec_mulVec]
    ring
  have right := lintegral_two 1 0 0 1 (app C s) (app (b - Cᵀ * L * C) s) hD hb' hF
  simp only [app, one_mulVec, zero_mulVec, WithLp.toLp_zero, add_zero, zero_add, WithLp.toLp_ofLp] at right
  simp_rw [left]
  rw [lintegral_two _ _ _ _ _ _ hb.posSemidef hcov hF]
  refine Eq.trans ?_ right.symm
  congr 2
  · ext i
    rcases i with i | i <;> simp [fromRows_mulVec, mulVec_mulVec, Matrix.mul_assoc, e1, Matrix.sub_mul]
  · simp only [rows_conj, fromBlocks_add, transpose_mul, transpose_sub,
      transpose_neg, transpose_one, transpose_transpose, transpose_zero, tbi, tL]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.zero_mul, Matrix.mul_zero, c1, c2, c3, c4, e1, e2, e3, e4]
    congr 1 <;> abel

end
open Finset
variable {α X : Type} {n : ℕ}
theorem mean_support (p : PMF α) (f : α → ℝ≥0∞) : mean p f = ∑' b : p.support, p b * f b := by
  refine (tsum_subtype_eq_of_support_subset (f := fun b => p b * f b) fun b hb => ?_).symm
  exact fun h => hb (by simp [h])
theorem measurable_mean [MeasurableSpace X] (p : PMF α) {g : X → α → ℝ≥0∞} (hg : ∀ a, Measurable fun e => g e a) :
    Measurable fun e => mean p (g e) := by
  have := p.support_countable.to_subtype
  simp_rw [mean_support]
  exact Measurable.tsum fun a => (hg a).const_mul _
theorem lintegral_mean [MeasurableSpace X] (μ : Measure X) (p : PMF α) {g : X → α → ℝ≥0∞}
    (hg : ∀ a, Measurable fun e => g e a) : ∫⁻ e, mean p (g e) ∂μ = mean p fun a => ∫⁻ e, g e a ∂μ := by
  have := p.support_countable.to_subtype
  simp_rw [mean_support]
  rw [lintegral_tsum (f := fun (a : p.support) e => p a * g e a) fun a => ((hg a).const_mul _).aemeasurable]
  exact tsum_congr fun a => lintegral_const_mul _ (hg a)
theorem times_mulVec {n : ℕ} (c : Fin 256 → ℤ) (y : Vec n ℝ) : times n c *ᵥ y = scale c y := by
  funext p
  simp only [mulVec, dotProduct, times, Matrix.of_apply, scale, ringMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp
/-- The squared norm of `y`, with the weight `S` at each root. -/
def energy (S : ℂ → ℝ) (y : Vec n ℝ) : ℝ :=
  ∑ p : Fin n, ∑ j, S (Challenge.zeta j) * ‖Challenge.ev (fun r => y (finProdFinEquiv (p, r))) j‖ ^ 2 / 256
theorem energy_spec (c : Fin 256 → ℤ) (y : Vec n ℝ) : ∑ i, scale c y i ^ 2 = energy (Challenge.spec c) y := by
  rw [sum_fpe]
  refine sum_congr rfl fun p _ => ?_
  have e : ∀ r, scale c y (finProdFinEquiv (p, r)) = Challenge.conv c (fun r => y (finProdFinEquiv (p, r))) r := fun r => by
    simp only [scale, ringMul, Challenge.conv, fpe_div, fpe_mod]
  have := Challenge.parseval (Challenge.conv c fun r => y (finProdFinEquiv (p, r)))
  simp_rw [Challenge.ev_conv, norm_mul, mul_pow] at this
  simp only [e, Challenge.spec, ← sum_div]
  rw [this]; ring
theorem energy_le {S : ℂ → ℝ} {B : ℝ} (h : ∀ j, S (Challenge.zeta j) ≤ B) (y : Vec n ℝ) : energy S y ≤ B * ∑ i, y i ^ 2 := by
  rw [sum_fpe, mul_sum]
  refine sum_le_sum fun p _ => ?_
  have := Challenge.parseval fun r => y (finProdFinEquiv (p, r))
  calc _ ≤ ∑ j, B * ‖Challenge.ev (fun r => y (finProdFinEquiv (p, r))) j‖ ^ 2 / 256 := by
        gcongr with j
        exact h j
    _ = _ := by rw [← sum_div, ← mul_sum, this]; ring
end Bridged
end Flurry
