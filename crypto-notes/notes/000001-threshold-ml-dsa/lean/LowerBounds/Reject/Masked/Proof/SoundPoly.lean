import LowerBounds.Reject.Masked.Proof.Tens
import LowerBounds.Reject.Gauss.Proof.Laplace
/-! # The score on one polynomial, and the Laplace transform of a sum over polynomials -/
noncomputable section
namespace LowerBounds.Reject.Masked.Sound
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

variable {T R n : ℕ} {κ : Type} [Fintype κ]

/-- The map that the vectors `Y h` and the challenge give on one polynomial. -/
def poly (θ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (Y : Fin T → Euc κ) : Euc (Fin T × Fin n) →L[ℝ] Euc (κ × Fin n) :=
  asMap fun p q => θ * C q.2 p.2 * Y q.1 p.1

theorem norm_sq_poly (θ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (Y : Fin T → Euc κ) (x : Euc (Fin T × Fin n)) :
    ‖poly θ C Y x‖ ^ 2 = ∑ b, ‖∑ h, (θ * ∑ a, C a b * x (h, a)) • Y h‖ ^ 2 := by
  rw [norm_sq_slices]
  refine sum_congr rfl fun b _ => ?_
  congr 2
  ext k
  refine (asMap_apply _ x (k, b)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun h _ => sum_congr rfl fun a _ => by ring

theorem poly_le {θ τ k : ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {Y : Fin T → Euc κ} (hk : 0 ≤ k)
    (hY : ∀ c : Fin T → ℝ, ‖∑ h, c h • Y h‖ ^ 2 ≤ k * ∑ h, c h ^ 2)
    (hC : ∀ v : Fin n → ℝ, ∑ b, (∑ a, C a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2) (x : Euc (Fin T × Fin n)) :
    ‖poly θ C Y x‖ ^ 2 ≤ θ ^ 2 * τ ^ 2 * k * ‖x‖ ^ 2 := by
  rw [norm_sq_poly, EuclideanSpace.real_norm_sq_eq x, Fintype.sum_prod_type]
  calc _ ≤ ∑ b, k * ∑ h, (θ * ∑ a, C a b * x (h, a)) ^ 2 := sum_le_sum fun b _ => hY _
    _ = k * θ ^ 2 * ∑ h, ∑ b, (∑ a, C a b * x (h, a)) ^ 2 := by
      rw [← mul_sum, sum_comm, mul_assoc]
      simp only [mul_pow, ← mul_sum]
    _ ≤ k * θ ^ 2 * ∑ h, τ ^ 2 * ∑ a, x (h, a) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => hC fun a => x (h, a)) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

theorem frob_poly (θ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (Y : Fin T → Euc κ) :
    frob (poly θ C Y) = θ ^ 2 * (∑ a, ∑ b, C a b ^ 2) * ∑ h, ‖Y h‖ ^ 2 := by
  have e : ∀ q : Fin T × Fin n, ‖poly θ C Y (EuclideanSpace.basisFun _ ℝ q)‖ ^ 2 =
      θ ^ 2 * (∑ b, C q.2 b ^ 2) * ‖Y q.1‖ ^ 2 := fun q => by
    rw [norm_sq_poly, mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single q.1, sum_eq_single q.2]
    · simp [norm_smul, mul_pow]
    · intro a _ ha; simp [Prod.ext_iff, ha]
    · simp
    · intro h _ hh; simp [Prod.ext_iff, hh]
    · simp
  simp only [frob, e, Fintype.sum_prod_type, ← sum_mul, ← mul_sum]

/-- The coefficients of polynomial `m`. -/
def restr (m : Fin R) (z : Euc (Fin T × (Fin R × Fin n))) : Euc (Fin T × Fin n) := WithLp.toLp 2 fun q => z (q.1, (m, q.2))

/-- A vector on polynomial `m`, with zeros elsewhere. -/
def emb (m : Fin R) (x : Euc (Fin T × Fin n)) : Euc (Fin T × (Fin R × Fin n)) :=
  WithLp.toLp 2 fun q => if q.2.1 = m then x (q.1, q.2.2) else 0

theorem inner_emb (m : Fin R) (x : Euc (Fin T × Fin n)) (z : Euc (Fin T × (Fin R × Fin n))) :
    ⟪emb m x, z⟫_ℝ = ⟪x, restr m z⟫_ℝ := by
  simp only [PiLp.inner_apply, emb, restr, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single m] <;> simp +contextual

theorem restr_emb (m m' : Fin R) (x : Euc (Fin T × Fin n)) : restr m (emb m' x) = if m = m' then x else 0 := by
  ext q; by_cases h : m = m' <;> simp [restr, emb, h]

theorem sum_restr (z : Euc (Fin T × (Fin R × Fin n))) : ∑ m, ‖restr m z‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, restr, Fintype.sum_prod_type]
  exact sum_comm

theorem norm_sq_axes {α β : Type} [Fintype α] [Fintype β] (B : Euc β →L[ℝ] Euc α) (b : OrthonormalBasis β ℝ (Euc β))
    (hb : Pairwise fun i j => ⟪B (b i), B (b j)⟫_ℝ = 0) (x : Euc β) :
    ‖B x‖ ^ 2 = ∑ i, ‖B (b i)‖ ^ 2 * ⟪b i, x⟫_ℝ ^ 2 := by
  classical
  conv_lhs => rw [← b.sum_repr' x, map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i]
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · intro j _ hj
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, hb hj.symm, mul_zero]
  · simp

theorem prod_le_rpow {ι : Type} [Fintype ι] {c : ι → ℝ} {l a t : ℝ} (ht : 0 ≤ t) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ l)
    (ha : 2 * l * a = ∑ i, c i) (hl : 0 ≤ l) :
    ∏ i, (1 + 2 * (t * c i)) ^ (-(1 / 2) : ℝ) ≤ (1 + 2 * l * t) ^ (-a) := by
  rcases hl.eq_or_lt with rfl | hl
  · have : ∀ i, c i = 0 := fun i => le_antisymm (hc i).2 (hc i).1
    simp [this]
  have h0 : 0 < 1 + 2 * l * t := by positivity
  have e : -a = ∑ i, c i / l * -(1 / 2) := by rw [← sum_mul, ← sum_div, ← ha]; field_simp
  rw [e, rpow_sum_of_pos h0]
  refine prod_le_prod₀ (fun i _ => by have := (hc i).1; positivity) fun i _ => ?_
  rw [rpow_mul h0.le]
  refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
  refine (rpow_one_add_le_one_add_mul_self (by linarith [mul_nonneg hl.le ht]) (div_nonneg (hc i).1 hl.le)
    ((div_le_one hl).2 (hc i).2)).trans_eq ?_
  field_simp

/-- The Laplace transform of a sum of squared lengths, one for each polynomial. -/
theorem laplace_sum {α : Type} [Fintype α] (B : Fin R → Euc (Fin T × Fin n) →L[ℝ] Euc α) {l : Fin R → ℝ} {a t : ℝ}
    (ht : 0 ≤ t) (hl0 : ∀ m, 0 ≤ l m) (hl : ∀ m x, ‖B m x‖ ^ 2 ≤ l m * ‖x‖ ^ 2) (ha : ∀ m, 2 * l m * a = frob (B m)) :
    ∫ z, exp (-((∑ m, ‖B m (restr m z)‖ ^ 2) * t)) ∂normal (Fin T × (Fin R × Fin n)) ≤
      ∏ m, (1 + 2 * l m * t) ^ (-a) := by
  choose b hb hs using fun m => exists_axes (B m)
  let v : Fin R × (Fin T × Fin n) → Euc (Fin T × (Fin R × Fin n)) := fun p => emb p.1 (b p.1 p.2)
  have hv : Pairwise fun p q => ⟪v p, v q⟫_ℝ = 0 := fun p q hpq => by
    simp only [v, inner_emb, restr_emb]
    split_ifs with h
    · obtain ⟨m, i⟩ := p
      obtain ⟨m', j⟩ := q
      obtain rfl : m = m' := h
      exact (b m).orthonormal.2 fun hij => hpq (by rw [show i = j from hij])
    · simp
  have hn : ∀ p, (‖v p‖ ^ 2).toNNReal = 1 := fun p => by
    rw [← real_inner_self_eq_norm_sq, inner_emb, restr_emb]; simp
  let f : Fin R × (Fin T × Fin n) → ℝ → ℝ := fun p w => exp (-(t * ‖B p.1 (b p.1 p.2)‖ ^ 2 * w ^ 2))
  have e : ∀ z, exp (-((∑ m, ‖B m (restr m z)‖ ^ 2) * t)) = ∏ p, f p ⟪v p, z⟫_ℝ := fun z => by
    simp only [f, v, ← exp_sum, inner_emb]
    rw [Fintype.sum_prod_type, sum_mul, ← sum_neg_distrib]
    refine congrArg exp (sum_congr rfl fun m _ => ?_)
    rw [norm_sq_axes (B m) (b m) (hb m), sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hm : Measurable fun z : Euc (Fin T × (Fin R × Fin n)) => fun p => ⟪v p, z⟫_ℝ := by fun_prop
  have hf : Measurable fun w : Fin R × (Fin T × Fin n) → ℝ => ∏ p, f p (w p) := by simp only [f]; fun_prop
  simp_rw [e]
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, map_inners v hv]
  simp_rw [hn]
  rw [integral_fintype_prod_eq_prod, Fintype.prod_prod_type]
  refine prod_le_prod₀ (fun m _ => prod_nonneg fun i _ => integral_nonneg fun w => (exp_pos _).le) fun m _ => ?_
  simp only [f]
  rw [prod_congr rfl fun i _ => Gauss.laplace_one (mul_nonneg ht (sq_nonneg _))]
  refine prod_le_rpow ht (fun i => ⟨sq_nonneg _, ?_⟩) ((ha m).trans (hs m).symm) (hl0 m)
  simpa using hl m (b m i)

end LowerBounds.Reject.Masked.Sound
