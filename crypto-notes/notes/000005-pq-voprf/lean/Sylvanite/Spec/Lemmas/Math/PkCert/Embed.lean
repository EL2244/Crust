import Sylvanite.Spec.Math.PkCert.Gram
/-! # Complex embeddings: Parseval, the Gram element at an embedding and its coefficient symmetry -/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset Complex
open scoped Real
variable {N : ℕ} [NeZero N]

/-- The root `exp (π i (2k+1) / N)` of `X^N + 1`. -/
noncomputable def root (N k : ℕ) : ℂ := exp ((π * (2 * k + 1) / N : ℝ) * I)

omit [NeZero N] in
theorem root_pow_eq (k j : ℕ) : root N k ^ j = exp ((π * (j * (2 * k + 1) : ℕ) / N : ℝ) * I) := by
  rw [root, ← exp_nat_mul]; congr 1; push_cast; ring

theorem root_pow (k : ℕ) : root N k ^ N = -1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [root, ← exp_nat_mul]
  have : (N : ℂ) * (((π * (2 * k + 1) / N : ℝ) : ℂ) * I) = k * (2 * π * I) + π * I := by
    push_cast; field_simp
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]

theorem norm_of_root {w : ℂ} (hw : w ^ N = -1) : ‖w‖ = 1 := by
  have : ‖w‖ ^ N = 1 := by rw [← norm_pow, hw]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N)).1 this

omit [NeZero N] in
theorem conj_root_pow {w : ℂ} (hw : w ^ N = -1) : (starRingEnd ℂ w) ^ N = -1 := by
  rw [← map_pow, hw]; simp

theorem mul_conj_root {w : ℂ} (hw : w ^ N = -1) : w * starRingEnd ℂ w = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_of_root hw]; simp

/-- Every root of `X^N + 1` is one of the `root N k`, `k < N`. -/
theorem exists_root {w : ℂ} (hw : w ^ N = -1) : ∃ k < N, w = root N k := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h0 : root N 0 ≠ 0 := exp_ne_zero _
  have h1 : (w / root N 0) ^ N = 1 := by rw [div_pow, hw, root_pow]; simp
  obtain ⟨k, hk, e⟩ := (isPrimitiveRoot_exp N (NeZero.ne N)).eq_pow_of_pow_eq_one h1
  refine ⟨k, hk, ?_⟩
  rw [eq_div_iff h0] at e
  rw [← e, ← exp_nat_mul, root, root, ← exp_add]
  congr 1; push_cast; field_simp; ring

theorem conj_root {k : ℕ} (hk : k < N) : starRingEnd ℂ (root N k) = root N (N - 1 - k) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [root, root, ← exp_conj, ← mul_one (exp _), ← exp_two_pi_mul_I, ← exp_add]
  congr 1
  have : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this, map_mul, conj_ofReal, conj_I]
  push_cast; field_simp; ring

theorem emb_conj {w : ℂ} (hw : w ^ N = -1) (a : Neg ℤ N) :
    emb w hw (conj a) = starRingEnd ℂ (emb w hw a) := by
  rw [evalAt_conj _ w _ hw (conj_root_pow hw) (mul_conj_root hw), evalAt_eq_sum, evalAt_eq_sum]
  simp

theorem emb_conj_root {w : ℂ} (hw : w ^ N = -1) (a : Neg ℤ N) :
    emb _ (conj_root_pow hw) a = starRingEnd ℂ (emb w hw a) := by
  rw [evalAt_eq_sum, evalAt_eq_sum]; simp

/-- Squared Frobenius norm of a family of ring elements at the embedding `w`. -/
noncomputable def frobSq {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) (w : ℂ) (hw : w ^ N = -1) : ℝ :=
  ∑ a, ‖emb w hw (P a)‖ ^ 2

omit [NeZero N] in
theorem frobSq_nonneg {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) (w : ℂ) (hw : w ^ N = -1) :
    0 ≤ frobSq P w hw := sum_nonneg fun _ _ => sq_nonneg _

theorem emb_gram {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) {w : ℂ} (hw : w ^ N = -1) :
    emb w hw (gram P) = (frobSq P w hw : ℝ) := by
  simp only [gram, frobSq, map_sum, map_mul, emb_conj, mul_conj, normSq_eq_norm_sq]
  push_cast; rfl

theorem frobSq_conj {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) {w : ℂ} (hw : w ^ N = -1) :
    frobSq P _ (conj_root_pow hw) = frobSq P w hw := by
  simp only [frobSq, emb_conj_root hw, norm_conj]

/-- Orthogonality of the powers of the roots. -/
theorem sum_root_pow (i j : Fin N) :
    ∑ k ∈ range N, root N k ^ (i : ℕ) * starRingEnd ℂ (root N k) ^ (j : ℕ)
      = if i = j then (N : ℂ) else 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs with h
  · subst h
    simp only [← mul_pow, mul_conj_root (root_pow _)]; simp
  · set z : ℂ := exp (2 * π * I / N) with hz
    have hzp : IsPrimitiveRoot z N := isPrimitiveRoot_exp N (NeZero.ne N)
    have hr : ∀ k, root N k = root N 0 * z ^ k := fun k => by
      rw [hz, ← exp_nat_mul, root, root, ← exp_add]; congr 1; push_cast; field_simp; ring
    have hz1 : z * starRingEnd ℂ z = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hzp.norm'_eq_one (NeZero.ne N)]; simp
    set u := z ^ (i : ℕ) * starRingEnd ℂ z ^ (j : ℕ) with hu
    have hu1 : u ≠ 1 := by
      intro e
      apply h
      have : z ^ (i : ℕ) = z ^ (j : ℕ) := by
        calc z ^ (i : ℕ) = z ^ (i : ℕ) * (z * starRingEnd ℂ z) ^ (j : ℕ) := by rw [hz1]; simp
          _ = u * z ^ (j : ℕ) := by rw [hu]; ring
          _ = z ^ (j : ℕ) := by rw [e, one_mul]
      exact Fin.ext (hzp.pow_inj i.2 j.2 this)
    have huN : u ^ N = 1 := by
      rw [hu, mul_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (j : ℕ), pow_mul, pow_mul,
        ← map_pow, hzp.pow_eq_one]; simp
    have : ∀ k, root N k ^ (i : ℕ) * starRingEnd ℂ (root N k) ^ (j : ℕ)
        = (root N 0 ^ (i : ℕ) * starRingEnd ℂ (root N 0) ^ (j : ℕ)) * u ^ k := fun k => by
      rw [hr k, hu, map_mul, map_pow]; ring
    rw [sum_congr rfl fun k _ => this k, ← mul_sum, geom_sum_eq hu1, huN]; simp

/-- Plancherel over the `N` embeddings. -/
theorem sum_emb_mul_conj (a b : Neg ℤ N) :
    ∑ k ∈ range N, emb _ (root_pow k) a * starRingEnd ℂ (emb _ (root_pow k) b)
      = N * ((∑ i, coeff a i * coeff b i : ℤ) : ℂ) := by
  simp only [evalAt_eq_sum, map_sum, sum_mul_sum, map_mul, map_pow, eq_intCast, map_intCast]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have : ∀ j : Fin N, ∑ k ∈ range N, ((coeff a i : ℤ) : ℂ) * root N k ^ (i : ℕ) *
      (((coeff b j : ℤ) : ℂ) * starRingEnd ℂ (root N k) ^ (j : ℕ))
      = ((coeff a i : ℤ) : ℂ) * ((coeff b j : ℤ) : ℂ) * if i = j then (N : ℂ) else 0 := fun j => by
    rw [← sum_root_pow, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp only [this]
  simp; ring

/-- Parseval. -/
theorem sum_norm_emb_sq (a : Neg ℤ N) :
    ∑ k ∈ range N, ‖emb _ (root_pow k) a‖ ^ 2 = N * (nsq a : ℝ) := by
  have := sum_emb_mul_conj a a
  simp only [mul_conj, normSq_eq_norm_sq, ← sq] at this
  rw [nsq]; exact_mod_cast this

theorem sum_frobSq {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) :
    ∑ k ∈ range N, frobSq P _ (root_pow k) = N * (nsqV P : ℝ) := by
  simp only [frobSq]
  rw [sum_comm]
  simp only [sum_norm_emb_sq, nsqV]
  push_cast; rw [mul_sum]

theorem coeff_x_pow {A : Type} [CommRing A] [Nontrivial A] (i j : Fin N) :
    coeff (x A N ^ (i : ℕ)) j = if i = j then 1 else 0 := by
  rw [coeff_apply, rep_x_pow, Polynomial.coeff_X_pow]; simp [Fin.val_inj, eq_comm]

/-- Coefficient `j` is the mean of `a(w) w^(-j)` over the embeddings. -/
theorem sum_emb_coeff (a : Neg ℤ N) (j : Fin N) :
    ∑ k ∈ range N, emb _ (root_pow k) a * starRingEnd ℂ (root N k) ^ (j : ℕ)
      = N * ((coeff a j : ℤ) : ℂ) := by
  have := sum_emb_mul_conj a (x ℤ N ^ (j : ℕ))
  simpa [evalAt_x, coeff_x_pow] using this

theorem coeff_gram_zero {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) : coeff (gram P) 0 = nsqV P := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := sum_emb_coeff (gram P) 0
  simp only [emb_gram, Fin.val_zero, pow_zero, mul_one] at h
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (sum_frobSq P)
  push_cast at h2
  rw [h2] at h
  exact_mod_cast (mul_left_cancel₀ hN h).symm

/-- A Gram element is antisymmetric in its coefficients: `G (N - j) = - G j`. -/
theorem coeff_gram_rev {ι : Type} [Fintype ι] (P : ι → Neg ℤ N) (i j : Fin N)
    (h : (i : ℕ) + j = N) : coeff (gram P) i = -coeff (gram P) j := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hi := sum_emb_coeff (gram P) i
  have hj := congrArg (starRingEnd ℂ) (sum_emb_coeff (gram P) j)
  simp only [emb_gram, map_sum, map_mul, conj_ofReal, map_pow, conj_conj, map_natCast,
    map_intCast] at hi hj
  have : ∀ k, starRingEnd ℂ (root N k) ^ (i : ℕ) = -root N k ^ (j : ℕ) := fun k => by
    have h1 := mul_conj_root (root_pow (N := N) k)
    have h2 := conj_root_pow (root_pow (N := N) k)
    calc starRingEnd ℂ (root N k) ^ (i : ℕ)
        = starRingEnd ℂ (root N k) ^ (i : ℕ) * (root N k * starRingEnd ℂ (root N k)) ^ (j : ℕ) := by
          rw [h1]; simp
      _ = starRingEnd ℂ (root N k) ^ ((i : ℕ) + j) * root N k ^ (j : ℕ) := by ring
      _ = _ := by rw [h, h2]; ring
  simp only [this, mul_neg, sum_neg_distrib] at hi
  rw [hj, ← mul_neg] at hi
  exact_mod_cast (mul_left_cancel₀ hN hi).symm

end Sylvanite.Math.PkCert
