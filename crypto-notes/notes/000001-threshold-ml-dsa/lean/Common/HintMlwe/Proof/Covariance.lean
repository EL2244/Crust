import Common.HintMlwe.Statement
import Common.HintMlwe.Proof.Mix
/-! # The covariance of the map is positive semidefinite

The bound `B` on one ring element passes to `n` elements, since the matrix acts on each alone, and to the transpose. -/
noncomputable section
open Matrix Finset
open scoped MatrixOrder

namespace Common.Gauss

variable {n N : ℕ}

lemma scale_single (c : Fin 256 → ℤ) (y : Vec n ℝ) (a : Fin (n * 256)) :
    ∑ k, scale c (Pi.single k (1 : ℝ)) a * y k = scale c y a := by
  simp only [scale, ringMul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_mul, zero_mul]

theorem stack_mulVec (o : Fin N → Out) (y : Vec n ℝ) (i : Fin N × Fin (n * 256)) :
    (stack n o *ᵥ y) i = scale (sampleInBall (o i.1)) y i.2 := by
  simp only [stack, mulVec, dotProduct, of_apply]
  exact scale_single _ y i.2

/-- Element `p` of `y`, as a vector of one element. -/
def part1 (y : Vec n ℝ) (p : Fin n) : Vec 1 ℝ := fun b => y (finProdFinEquiv (p, b.modNat))

lemma fpe_div {m : ℕ} (p : Fin m) (r : Fin 256) : (finProdFinEquiv (p, r)).divNat = p := by
  have h := finProdFinEquiv.symm_apply_apply (p, r)
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.fst h

lemma fpe_mod {m : ℕ} (p : Fin m) (r : Fin 256) : (finProdFinEquiv (p, r)).modNat = r := by
  have h := finProdFinEquiv.symm_apply_apply (p, r)
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.snd h

lemma scale_part (c : Fin 256 → ℤ) (y : Vec n ℝ) (p : Fin n) (r : Fin 256) :
    scale c y (finProdFinEquiv (p, r)) = scale c (part1 y p) (finProdFinEquiv (0, r)) := by
  simp only [scale, ringMul, part1, fpe_div, fpe_mod]

lemma bound_one {B : ℝ} (o : Fin N → Out) (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef) (v : Vec 1 ℝ) :
    (stack 1 o *ᵥ v) ⬝ᵥ (stack 1 o *ᵥ v) ≤ B * (v ⬝ᵥ v) := by
  have h := (posSemidef_iff_dotProduct_mulVec.mp hP).2 v
  have e : v ⬝ᵥ ((stack 1 o)ᵀ *ᵥ (stack 1 o *ᵥ v)) = (stack 1 o *ᵥ v) ⬝ᵥ (stack 1 o *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, e] at h
  linarith

lemma sum_fpe {m : ℕ} (f : Fin (m * 256) → ℝ) : ∑ a, f a = ∑ p : Fin m, ∑ r : Fin 256, f (finProdFinEquiv (p, r)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

lemma bound_all {B : ℝ} (o : Fin N → Out) (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef) (v : Vec n ℝ) :
    (stack n o *ᵥ v) ⬝ᵥ (stack n o *ᵥ v) ≤ B * (v ⬝ᵥ v) := by
  have hsplit : ∀ (m : ℕ) (w : Vec m ℝ), (stack m o *ᵥ w) ⬝ᵥ (stack m o *ᵥ w) =
      ∑ p : Fin m, ∑ i : Fin N, ∑ r : Fin 256, scale (sampleInBall (o i)) w (finProdFinEquiv (p, r)) ^ 2 := by
    intro m w
    simp only [dotProduct, stack_mulVec, Fintype.sum_prod_type, ← sq]
    conv_lhs => enter [2, i]; rw [sum_fpe (fun a => scale (sampleInBall (o i)) w a ^ 2)]
    rw [Finset.sum_comm]
  have h1 : ∀ p : Fin n, ∑ i : Fin N, ∑ r : Fin 256, scale (sampleInBall (o i)) v (finProdFinEquiv (p, r)) ^ 2 ≤
      B * ∑ r : Fin 256, v (finProdFinEquiv (p, r)) ^ 2 := by
    intro p
    have h := bound_one o hP (part1 v p)
    rw [hsplit 1] at h
    simp only [Fin.sum_univ_one] at h
    have e1 : ∀ i r, scale (sampleInBall (o i)) v (finProdFinEquiv (p, r)) =
        scale (sampleInBall (o i)) (part1 v p) (finProdFinEquiv (0, r)) := fun i r => scale_part _ v p r
    have e2 : part1 v p ⬝ᵥ part1 v p = ∑ r : Fin 256, v (finProdFinEquiv (p, r)) ^ 2 := by
      rw [dotProduct, sum_fpe]
      simp only [Fin.sum_univ_one, part1, fpe_mod, sq]
    simp only [e1, ← e2]
    exact h
  rw [hsplit n, dotProduct, sum_fpe, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  simpa only [sq] using h1 p

/-- `|Cᵀ x|² ≤ B |x|²`. -/
lemma bound_transpose {B : ℝ} (hB : 0 ≤ B) (o : Fin N → Out) (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef)
    (x : Fin N × Fin (n * 256) → ℝ) :
    ((stack n o)ᵀ *ᵥ x) ⬝ᵥ ((stack n o)ᵀ *ᵥ x) ≤ B * (x ⬝ᵥ x) := by
  set w := (stack n o)ᵀ *ᵥ x
  have e : w ⬝ᵥ w = x ⬝ᵥ (stack n o *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have cs : (x ⬝ᵥ (stack n o *ᵥ w)) ^ 2 ≤ (x ⬝ᵥ x) * ((stack n o *ᵥ w) ⬝ᵥ (stack n o *ᵥ w)) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hb := bound_all o hP w
  have hx : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hw : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← e] at cs
  have h2 : (w ⬝ᵥ w) ^ 2 ≤ (x ⬝ᵥ x) * (B * (w ⬝ᵥ w)) := cs.trans (mul_le_mul_of_nonneg_left hb hx)
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- The covariance `s0 (I - C Cᵀ/B)` is positive semidefinite. -/
theorem cov_psd {B s0 : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s0) (o : Fin N → Out)
    (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef) :
    (s0 • (1 - B⁻¹ • (stack n o * (stack n o)ᵀ))).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    rw [transpose_smul, transpose_sub, transpose_one, transpose_smul, transpose_mul, transpose_transpose]
  · rw [star_trivial, quad_cov]
    have hb := bound_transpose hB.le o hP x
    have : B⁻¹ * (((stack n o)ᵀ *ᵥ x) ⬝ᵥ ((stack n o)ᵀ *ᵥ x)) ≤ x ⬝ᵥ x := by
      rw [inv_mul_le_iff₀ hB]; exact hb
    exact mul_nonneg hs0 (by linarith)

end Common.Gauss
