import MoulinTracked.Proof.Lines35.LayGauss

open MeasureTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Lay

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines35.Quad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K : Matrix ι ι ℝ} {g : ι → ℝ} {c : ℝ}

lemma tr_one (hs : Kᵀ = K) (g : ι → ℝ) (c : ℝ) :
    (K - c • vecMulVec g g).trace = K.trace - c * (g ⬝ᵥ g) ∧
    ((K - c • vecMulVec g g) ^ 2).trace = (K ^ 2).trace - 2 * c * (g ⬝ᵥ K *ᵥ g) + c ^ 2 * (g ⬝ᵥ g) ^ 2 ∧
    ((K - c • vecMulVec g g) ^ 3).trace = (K ^ 3).trace - 3 * c * (K *ᵥ g ⬝ᵥ K *ᵥ g) + 3 * c ^ 2 * (g ⬝ᵥ g) * (g ⬝ᵥ K *ᵥ g) -
      c ^ 3 * (g ⬝ᵥ g) ^ 3 ∧
    ((K - c • vecMulVec g g) ^ 4).trace = (K ^ 4).trace - 4 * c * (K *ᵥ g ⬝ᵥ K *ᵥ K *ᵥ g) +
      4 * c ^ 2 * (g ⬝ᵥ g) * (K *ᵥ g ⬝ᵥ K *ᵥ g) + 2 * c ^ 2 * (g ⬝ᵥ K *ᵥ g) ^ 2 - 4 * c ^ 3 * (g ⬝ᵥ g) ^ 2 * (g ⬝ᵥ K *ᵥ g) +
      c ^ 4 * (g ⬝ᵥ g) ^ 4 := by
  have v : ∀ x, x ᵥ* K = K *ᵥ x := fun x => by rw [← hs, vecMul_transpose, hs]
  have s : ∀ x y, K *ᵥ x ⬝ᵥ y = x ⬝ᵥ K *ᵥ y := fun x y => by rw [dotProduct_mulVec, v]
  have c1 : K *ᵥ g ⬝ᵥ g = g ⬝ᵥ K *ᵥ g := s _ _
  have c2 : K *ᵥ K *ᵥ g ⬝ᵥ g = K *ᵥ g ⬝ᵥ K *ᵥ g := s _ _
  have c2' : g ⬝ᵥ K *ᵥ K *ᵥ g = K *ᵥ g ⬝ᵥ K *ᵥ g := (s _ _).symm
  have c3 : K *ᵥ K *ᵥ K *ᵥ g ⬝ᵥ g = K *ᵥ g ⬝ᵥ K *ᵥ K *ᵥ g := (s _ _).trans (s _ _)
  have c3' : g ⬝ᵥ K *ᵥ K *ᵥ K *ᵥ g = K *ᵥ g ⬝ᵥ K *ᵥ K *ᵥ g := (s _ _).symm
  have c3'' : K *ᵥ K *ᵥ g ⬝ᵥ K *ᵥ g = K *ᵥ g ⬝ᵥ K *ᵥ K *ᵥ g := s _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  all_goals simp only [mul_vecMulVec, vecMulVec_mul, v, ← mulVec_mulVec, vecMulVec_mulVec, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul,
      op_smul_eq_smul, smul_dotProduct, c1, c2, c2', c3, c3', c3'']
  all_goals ring

lemma tr_shift (h0 : J.trace = 0) (c : ℝ) : (J + c • 1).trace = c * Fintype.card ι ∧
    ((J + c • 1) ^ 2).trace = (J ^ 2).trace + c ^ 2 * Fintype.card ι ∧
    ((J + c • 1) ^ 3).trace = (J ^ 3).trace + 3 * c * (J ^ 2).trace + c ^ 3 * Fintype.card ι ∧
    ((J + c • 1) ^ 4).trace = (J ^ 4).trace + 4 * c * (J ^ 3).trace + 6 * c ^ 2 * (J ^ 2).trace + c ^ 4 * Fintype.card ι := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, trace_add, trace_smul, trace_one, smul_eq_mul, h0] <;> ring

lemma qf_add (A B : Matrix ι ι ℝ) (x : ι → ℝ) : qf (A + B) x = qf A x + qf B x := by simp only [qf, add_mulVec, dotProduct_add]
lemma qf_sub (A B : Matrix ι ι ℝ) (x : ι → ℝ) : qf (A - B) x = qf A x - qf B x := by simp only [qf, sub_mulVec, dotProduct_sub]
lemma qf_smul (c : ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) : qf (c • A) x = c * qf A x := by
  simp only [qf, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma qf_vec (g x : ι → ℝ) : qf (vecMulVec g g) x = (g ⬝ᵥ x) ^ 2 := by
  rw [qf, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_comm x, smul_eq_mul, pow_two]

lemma ind_le {a : ℝ} (h : a = 0 ∨ a = 1) (x : ℝ) : a * a * x ^ 2 ≤ x * x := by
  rcases h with h | h <;> rw [h] <;> nlinarith [sq_nonneg x]

lemma cube_le {c N A m : ℝ} (c0 : 0 ≤ c) (N0 : 0 < N) (cs : A ^ 2 ≤ N * m) : 3 * c ^ 2 * N * A - c ^ 3 * N ^ 3 ≤ 3 * c * m := by
  refine le_of_mul_le_mul_left ?_ N0
  nlinarith [mul_le_mul_of_nonneg_left cs c0, mul_nonneg c0 (sq_nonneg (A - c * N ^ 2 / 2)), mul_nonneg c0 (sq_nonneg (c * N ^ 2))]

lemma signs_lin (hs : Jᵀ = J) (h0 : ∀ i, J i i = 0) (t α : ℝ) (g : ι → ℝ) :
    ∑ ζ : ι → Bool, ENNReal.ofReal (Real.exp (t * qf J (sgn ζ) + α * (g ⬝ᵥ sgn ζ))) ≤
      2 ^ Fintype.card ι * ∫⁻ x, ENNReal.ofReal (Real.exp (t * qf J x + α * (g ⬝ᵥ x))) ∂γ ι :=
  signs_aff (F := fun x => t * qf J x + α * (g ⬝ᵥ x)) (by unfold qf dotProduct mulVec dotProduct; fun_prop)
    fun x i => ⟨t * qf J (Function.update x i 0) + α * (g ⬝ᵥ Function.update x i 0),
      t * (2 * (J *ᵥ Function.update x i 0) i) + α * g i, fun z => by
        have e : Function.update x i z = Function.update x i 0 + z • Pi.single i (1 : ℝ) := by
          funext j; by_cases h : j = i
          · subst h; simp
          · simp [h]
        show t * qf J (Function.update x i z) + α * (g ⬝ᵥ Function.update x i z) = _
        rw [qf_update hs h0, e, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul]; ring⟩

theorem quad_lay (hs : Jᵀ = J) (h0 : ∀ i, J i i = 0) (hn : ∀ i j, 0 ≤ J i j) (hg : ∀ i, g i = 0 ∨ g i = 1) (c0 : 0 ≤ c)
    {N μ t b α T2 T3 T4 A B q : ℝ} (hN : g ⬝ᵥ g = N) (N0 : 0 < N)
    (hq : ∀ z, qf J z + c * (z ⬝ᵥ z) - c * (g ⬝ᵥ z) ^ 2 ≤ μ * (z ⬝ᵥ z - (g ⬝ᵥ z) ^ 2 / N)) (μ0 : 0 ≤ μ) (ht : 0 ≤ t)
    (hb : 2 * t * μ ≤ b) (hb1 : b < 1) (n : ℕ) (h2 : (J ^ 2).trace ≤ T2) (h3 : (J ^ 3).trace ≤ T3) (h4 : (J ^ 4).trace ≤ T4)
    (hA : qf J g + c * N = A) (hB : (J *ᵥ g + c • g) ⬝ᵥ (J *ᵥ g + c • g) ≤ B)
    (hv : t * (c * Fintype.card ι - c * N) + t ^ 2 * (T2 + c ^ 2 * Fintype.card ι - 2 * c * A + c ^ 2 * N ^ 2) +
      (2 * t) ^ 3 * (T3 + 3 * c * T2 + c ^ 3 * Fintype.card ι) / 6 + c4 b n * (2 * t) ^ 4 * (T4 + 4 * c * T3 + 6 * c ^ 2 * T2 +
        c ^ 4 * Fintype.card ι + 4 * c ^ 2 * N * B + 2 * c ^ 2 * A ^ 2 - 4 * c ^ 3 * N ^ 2 * A + c ^ 4 * N ^ 4) ≤ q) :
    avg (fun ζ : ι → Bool => Real.exp (t * (qf J (sgn ζ) - c * (g ⬝ᵥ sgn ζ) ^ 2 + c * N) + α * (g ⬝ᵥ sgn ζ))) ≤
      Real.exp (q + N * α ^ 2 / 2) := by
  set K := J + c • (1 : Matrix ι ι ℝ) with hK
  have sK : Kᵀ = K := by rw [hK, transpose_add, hs, transpose_smul, transpose_one]
  have Kv : ∀ x, K *ᵥ x = J *ᵥ x + c • x := fun x => by rw [hK, add_mulVec, smul_mulVec, one_mulVec]
  have g0 : ∀ i, 0 ≤ g i := fun i => by rcases hg i with h | h <;> rw [h]; norm_num
  have nn : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ (K *ᵥ x) i := fun x hx i => by
    rw [Kv]; exact add_nonneg (sum_nonneg fun j _ => mul_nonneg (hn i j) (hx j)) (mul_nonneg c0 (hx i))
  obtain ⟨a1, a2, a3, a4⟩ := tr_one sK g c
  obtain ⟨b1, b2, b3, b4⟩ := tr_shift (J := J) (by simp [trace, h0]) c
  rw [← hK] at b1 b2 b3 b4
  have m1 : g ⬝ᵥ K *ᵥ g = A := by rw [Kv, dotProduct_add, dotProduct_smul, hN, ← hA]; rfl
  have m2 : K *ᵥ g ⬝ᵥ K *ᵥ g ≤ B := by rwa [Kv]
  have m3 : 0 ≤ K *ᵥ g ⬝ᵥ K *ᵥ K *ᵥ g := sum_nonneg fun i _ => mul_nonneg (nn g g0 i) (nn _ (nn g g0) i)
  have cs : A ^ 2 ≤ N * (K *ᵥ g ⬝ᵥ K *ᵥ g) := by
    have := sum_mul_sq_le_sq_mul_sq univ g (K *ᵥ g)
    simp only [pow_two (g _), pow_two ((K *ᵥ g) _)] at this
    rw [← m1, ← hN]; exact this
  rw [hN, m1] at a2 a3 a4
  rw [hN] at a1
  have key := gauss_le (M := K - c • vecMulVec g g) (α := α) (by
      rw [transpose_sub, sK, transpose_smul, transpose_vecMulVec]) hN N0 (fun z => by
      rw [qf_sub, qf_smul, qf_vec, hK, qf_add, qf_smul, show qf 1 z = z ⬝ᵥ z by rw [qf, one_mulVec]]; exact hq z) μ0 ht hb hb1 n
    (T1 := c * Fintype.card ι - c * N) (T2 := T2 + c ^ 2 * Fintype.card ι - 2 * c * A + c ^ 2 * N ^ 2)
    (T3 := T3 + 3 * c * T2 + c ^ 3 * Fintype.card ι) (T4 := T4 + 4 * c * T3 + 6 * c ^ 2 * T2 +
        c ^ 4 * Fintype.card ι + 4 * c ^ 2 * N * B + 2 * c ^ 2 * A ^ 2 - 4 * c ^ 3 * N ^ 2 * A + c ^ 4 * N ^ 4)
    (by rw [a1, b1]) (by rw [a2, b2]; linarith) (by
      have e1 := mul_le_mul_of_nonneg_left h2 c0
      have e2 := cube_le c0 N0 cs
      rw [a3, b3]; linarith) (by
      have e1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
      have e2 := mul_le_mul_of_nonneg_left h3 c0
      have e3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ c ^ 2 * N by positivity)
      have e4 := mul_nonneg c0 m3
      rw [a4, b4]; linarith)
  let J' := J - c • (vecMulVec g g - diagonal fun i => g i * g i)
  have s' : J'ᵀ = J' := by simp only [J', transpose_sub, hs, transpose_smul, transpose_vecMulVec, diagonal_transpose]
  have z' : ∀ i, J' i i = 0 := fun i => by simp [J', h0, vecMulVec_apply]
  have e' : ∀ x, qf J' x = qf J x - c * (g ⬝ᵥ x) ^ 2 + c * ∑ i, g i * g i * x i ^ 2 := fun x => by
    rw [qf_sub, qf_smul, qf_sub, qf_vec, show qf (diagonal fun i => g i * g i) x = ∑ i, g i * g i * x i ^ 2 from
      sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring]
    ring
  clear_value J'
  have sg := signs_lin s' z' t α g
  have up : ∫⁻ x, ENNReal.ofReal (Real.exp (t * qf J' x + α * (g ⬝ᵥ x))) ∂γ ι ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp (t * qf (K - c • vecMulVec g g) z + α * (g ⬝ᵥ z))) ∂γ ι :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left (by
      have : ∑ i, g i * g i * x i ^ 2 ≤ x ⬝ᵥ x := sum_le_sum fun i _ => ind_le (hg i) (x i)
      rw [e', qf_sub, qf_smul, qf_vec, hK, qf_add, qf_smul, show qf 1 x = x ⬝ᵥ x by rw [qf, one_mulVec]]
      linarith [mul_le_mul_of_nonneg_left this c0]) ht) le_rfl))
  have fin := sg.trans (mul_le_mul_right (up.trans key) _)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at fin
  rw [avg, div_le_iff₀' (by positivity)]
  refine le_trans (le_of_eq (sum_congr rfl fun ζ _ => ?_)) (fin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (add_le_add hv le_rfl)) (by positivity)))
  rw [e', sum_congr rfl (g := fun i => g i * g i) fun i _ => by
    rw [show sgn ζ i ^ 2 = 1 by unfold sgn; split <;> norm_num, mul_one], ← hN]
  rfl

end MoulinTracked.Proof.Lines35.Lay
