import Sylvanite.Proof.Math.Live.KeyIndep
import Sylvanite.Spec.Lemmas.Math.PkCert.GroupMore
import Sylvanite.Proof.Math.PkCert.Gram
import Sylvanite.Proof.Math.Privacy.Embed
import Sylvanite.Proof.Math.Privacy.Lemma1
/-! Tails of norms of ring matrices applied to CBD(2) vectors. -/
set_option linter.unusedSectionVars false
open ENNReal Matrix Finset
namespace Sylvanite.Live
open Privacy Sylvanite.Neg
variable {α ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] {N : ℕ} [NeZero N]

section Real
variable {I J : Type} [Fintype I] [Fintype J]

theorem op_transpose (B : Matrix J I ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x, ∑ i, (B *ᵥ x) i ^ 2 ≤ s * ∑ j, x j ^ 2) (y : J → ℝ) :
    ∑ i, (Bᵀ *ᵥ y) i ^ 2 ≤ s * ∑ j, y j ^ 2 := by
  set z := Bᵀ *ᵥ y with hz
  have e : ∑ i, z i ^ 2 = ∑ j, y j * (B *ᵥ z) j := by
    change _ = y ⬝ᵥ B *ᵥ z
    rw [dotProduct_mulVec, ← mulVec_transpose, ← hz]
    simp [dotProduct, sq]
  have h1 := sum_mul_sq_le_sq_mul_sq univ y (B *ᵥ z)
  have h2 := h z
  have h3 : 0 ≤ ∑ j, y j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← e] at h1
  rcases h4.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

theorem gram_le_op (B : Matrix J I ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x, ∑ i, (B *ᵥ x) i ^ 2 ≤ s * ∑ j, x j ^ 2) :
    ∑ j, ∑ k, (Bᵀ * B) j k ^ 2 ≤ s * ∑ i, ∑ j, B i j ^ 2 := by
  rw [sum_comm, sum_comm (f := fun i j => B i j ^ 2), mul_sum]
  exact sum_le_sum fun k _ => op_transpose B hs h fun i => B i k

theorem frob_add_le (A B : Matrix I I ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∑ j, ∑ k, A j k ^ 2 ≤ a ^ 2) (hB : ∑ j, ∑ k, B j k ^ 2 ≤ b ^ 2) :
    ∑ j, ∑ k, (A + B) j k ^ 2 ≤ (a + b) ^ 2 := by
  rw [← Fintype.sum_prod_type'] at *
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p : I × I => A p.1 p.2) fun p => B p.1 p.2
  have h1 := mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h2 := (abs_le_of_sq_le_sq' (h.trans (h1.trans_eq (mul_pow a b 2).symm)) (by positivity)).2
  simp only [Matrix.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith
end Real

/-- The real matrix that acts on coefficients as `M` does. -/
noncomputable def realMat (M : Matrix κ ι (Neg ℤ N)) : Matrix (κ × Fin N) (ι × Fin N) ℝ :=
  fun p q => ((coeff (M p.1 q.1 * x ℤ N ^ (q.2 : ℕ)) p.2 : ℤ) : ℝ)

theorem realMat_mulVec (M : Matrix κ ι (Neg ℤ N)) (a : ι → Neg ℤ N) (p : κ × Fin N) :
    (realMat M *ᵥ fun q : ι × Fin N => ((coeff (a q.1) q.2 : ℤ) : ℝ)) p =
      ((coeff ((M *ᵥ a) p.1) p.2 : ℤ) : ℝ) := by
  simp only [mulVec, dotProduct, realMat, Fintype.sum_prod_type, map_sum, Finset.sum_apply]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [eq_sum (a j)]
  simp only [mul_sum, mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem realMat_op (M : Matrix κ ι (Neg ℤ N)) {s : ℝ}
    (h : ∀ a, (nsqV (M *ᵥ a) : ℝ) ≤ s * nsqV a) (y : ι × Fin N → ℝ) :
    ∑ p, (realMat M *ᵥ y) p ^ 2 ≤ s * ∑ q, y q ^ 2 := by
  refine real_bound_of_int _ (fun n => ?_) y
  obtain ⟨a, rfl⟩ := (coordV ι N).surjective n
  have := h a
  rw [← sqNorm_coordV, ← sqNorm_coordV] at this
  simpa only [coordV_apply, realMat_mulVec, sqNorm] using this

theorem realMat_frob (M : Matrix κ ι (Neg ℤ N)) :
    ∑ p, ∑ q, realMat M p q ^ 2 = N * ∑ i, ∑ j, (nsq (M i j) : ℝ) := by
  have e : ∀ i j (k : Fin N), ∑ l, ((coeff (M i j * x ℤ N ^ (k : ℕ)) l : ℤ) : ℝ) ^ 2 = nsq (M i j) := by
    intro i j k
    rw [← nsq_x_pow_mul k, mul_comm]; simp [nsq]
  simp only [realMat, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]; simp [e]

theorem realMat_rows_gram (A : Matrix κ ι (Neg ℤ N)) (B : Matrix κ' ι (Neg ℤ N)) :
    (realMat (fromRows A B))ᵀ * realMat (fromRows A B)
      = (realMat A)ᵀ * realMat A + (realMat B)ᵀ * realMat B := by
  ext p q
  simp [mul_apply, realMat, Fintype.sum_prod_type]

open Math.PkCert in
theorem realMat_scalar_gram [DecidableEq ι] (t : Neg ℤ N) :
    ∑ p, ∑ q, ((realMat (scalar ι t))ᵀ * realMat (scalar ι t)) p q ^ 2
      = Fintype.card ι * ∑ k ∈ range N, ‖emb _ (Math.PkCert.root_pow k) t‖ ^ 4 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e (i j : Fin N) : ∑ l, coeff (t * x ℤ N ^ (i : ℕ)) l * coeff (t * x ℤ N ^ (j : ℕ)) l
      = coeff (x ℤ N ^ (i : ℕ) * (t * conj t)) j := by
    have h1 := sum_emb_mul_conj (t * x ℤ N ^ (i : ℕ)) (t * x ℤ N ^ (j : ℕ))
    have h2 := sum_emb_coeff (x ℤ N ^ (i : ℕ) * (t * conj t)) j
    have : (N : ℂ) * _ = N * _ := h1.symm.trans ((sum_congr rfl fun k _ => by
      simp only [map_mul, map_pow, Math.PkCert.emb_conj, Neg.evalAt_x]; ring).trans h2)
    exact_mod_cast mul_left_cancel₀ hN this
  have e2 (p q : ι × Fin N) : ((realMat (scalar ι t))ᵀ * realMat (scalar ι t)) p q
      = if p.1 = q.1 then ((coeff (x ℤ N ^ (p.2 : ℕ) * (t * conj t)) q.2 : ℤ) : ℝ) else 0 := by
    simp only [mul_apply, transpose_apply, realMat, Fintype.sum_prod_type, scalar_apply,
      diagonal_apply]
    rw [sum_eq_single p.1 (fun b _ hb => by simp [hb]) (by simp)]
    split_ifs with h1 h
    · rw [← e]; push_cast; simp
    · simp
    all_goals simp at h1
  have e3 : (N : ℝ) * nsq (t * conj t) = ∑ k ∈ range N, ‖emb _ (Math.PkCert.root_pow k) t‖ ^ 4 := by
    rw [← sum_norm_emb_sq]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, Math.PkCert.emb_conj, norm_mul, Complex.norm_conj]; ring
  have e4 (i : Fin N) : ∑ j, ((coeff (x ℤ N ^ (i : ℕ) * (t * conj t)) j : ℤ) : ℝ) ^ 2
      = nsq (t * conj t) := by
    rw [← nsq_x_pow_mul i]; simp [nsq]
  simp only [e2, Fintype.sum_prod_type, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true, e4, ← e3]
  simp

/-- The tail of `‖M x + c‖²` for a CBD(2) vector `x`. -/
theorem ring_tail {p : PMF α} {a : α → ι → Neg ℤ N} (ha : Cbd p a)
    (M : Matrix κ ι (Neg ℤ N)) (c : κ → Neg ℤ N) {s F V C u : ℝ} (T : ℝ) (hs : 0 < s) (h0 : 0 ≤ u)
    (h1 : u < 1) (hop : ∀ a, (nsqV (M *ᵥ a) : ℝ) ≤ s * nsqV a)
    (hF : N * ∑ i, ∑ j, (nsq (M i j) : ℝ) ≤ F)
    (hV : ∑ p, ∑ q, ((realMat M)ᵀ * realMat M) p q ^ 2 ≤ V) (hC : (nsqV c : ℝ) ≤ C) :
    Pr p (fun o => T < nsqV (M *ᵥ a o + c)) ≤ ENNReal.ofReal
      (Real.exp (u / (2 * s) * (F + C / (1 - u) - T) + (u / (2 * s)) ^ 2 * V / (1 - u))) := by
  have h := quadTailV ha.subG one_pos (realMat M) (fun p => ((coeff (c p.1) p.2 : ℤ) : ℝ)) (C := C) T hs h0 h1
    (realMat_op M hop) ((realMat_frob M).trans_le hF) hV
    (by rw [← sqNorm_coordV] at hC; exact hC)
  simp only [mul_one, one_mul, realMat_mulVec] at h
  refine le_trans (le_of_eq ?_) h
  congr 3; funext o
  rw [← sqNorm_coordV]; simp [sqNorm]

/-- The tail of `∑ |a_i(w)|²` at one embedding. -/
theorem emb_tail (hN : Even N) {p : PMF α} {a : α → ι → Neg ℤ N} (ha : Cbd p a)
    {w : ℂ} (hw : w ^ N = -1) {u : ℝ} (T : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    Pr p (fun o => T < Math.PkCert.frobSq (a o) w hw) ≤
      ENNReal.ofReal ((1 - u)⁻¹ ^ Fintype.card ι * Real.exp (-(u * T / N))) := by
  classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let B : Matrix (ι × Bool) (ι × Fin N) ℝ := fun p q =>
    if p.1 = q.1 then (if p.2 then (w ^ (q.2 : ℕ)).re else (w ^ (q.2 : ℕ)).im) else 0
  have hB (b : ι → Neg ℤ N) : ∑ p, (B *ᵥ fun q : ι × Fin N => ((coeff (b q.1) q.2 : ℤ) : ℝ)) p ^ 2
      = Math.PkCert.frobSq b w hw := by
    simp only [Math.PkCert.frobSq, Fintype.sum_prod_type, B, mulVec, dotProduct, ite_mul, zero_mul,
      sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true, Fintype.sum_bool]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, emb_eq_sum, Complex.re_sum, Complex.im_sum]
    simp [sq, mul_comm]
  have h := quadTail ha.subG one_pos B 0 (s := N / 2) (C := 0) (n := Fintype.card ι) T (by positivity) h0 h1
    (real_bound_of_int _ fun n => by
      obtain ⟨b, rfl⟩ := (coordV ι N).surjective n
      simp only [coordV_apply, hB, sqNorm_coordV, Math.PkCert.frobSq, nsqV]
      push_cast
      rw [mul_sum]
      exact sum_le_sum fun i _ => emb_sq_le hN w hw _)
    (by
      have e (j : ℕ) : (w ^ j).re ^ 2 + (w ^ j).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, norm_pow, norm_root hw]; simp
      simp only [Fintype.sum_prod_type, B, Fintype.sum_bool, ite_pow, ← sum_add_distrib]
      simp [ite_add_ite, e]
      linarith)
    (by simp)
  simp only [Pi.zero_apply, add_zero, hB] at h
  refine h.trans (le_of_eq ?_)
  congr 3; field_simp; ring

end Sylvanite.Live
