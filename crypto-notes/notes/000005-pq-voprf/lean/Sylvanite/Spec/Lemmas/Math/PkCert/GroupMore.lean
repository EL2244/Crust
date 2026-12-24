import Sylvanite.Spec.Math.PkCert.Group
/-!
Coefficient symmetries and a cosine expansion of the Gram element `gram P`, with a Parseval bound, the cosine-table
error bound, and a bound on `frobSq` at roots from table sums.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
open scoped Real
variable {N h : ℕ} [NeZero N] {ι : Type} [Fintype ι]

theorem cf_eq {A : Type} [CommRing A] (a : Neg A N) {j : ℕ} (hj : j < N) :
    cf a j = coeff a ⟨j, hj⟩ := rfl

theorem cf_gram_rev (P : ι → Neg ℤ N) {i : ℕ} (h0 : 0 < i) (hi : i < N) :
    cf (gram P) (N - i) = -cf (gram P) i :=
  coeff_gram_rev P ⟨N - i, by omega⟩ ⟨i, hi⟩ (by simp; omega)

theorem cf_gram_zero (P : ι → Neg ℤ N) : cf (gram P) 0 = nsqV P := coeff_gram_zero P

theorem cf_gram_half (hN : N = 2 * h) (P : ι → Neg ℤ N) : cf (gram P) h = 0 := by
  have := NeZero.ne N
  have h1 := cf_gram_rev P (i := h) (by omega) (by omega)
  rw [show N - h = h by omega] at h1
  omega

/-- The cosine form of the Gram element. -/
theorem frobSq_eq_cos (hN : N = 2 * h) (P : ι → Neg ℤ N) (k : ℕ) :
    frobSq P _ (root_pow k) = nsqV P +
      ∑ j ∈ Ico 1 h, ((cf (gram P) j : ℤ) : ℝ) * (2 * Real.cos (π * (j * (2 * k + 1) : ℕ) / N)) := by
  have hN0 := NeZero.ne N
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  have h1 := congrArg Complex.re (emb_gram P (root_pow (N := N) k))
  rw [Complex.ofReal_re, evalAt_eq_sum] at h1
  have h2 : ∑ i : Fin N, (Int.castRingHom ℂ) (coeff (gram P) i) * root N k ^ (i : ℕ)
      = ∑ i ∈ range N, (((cf (gram P) i : ℤ) : ℝ) : ℂ) * root N k ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (((cf (gram P) i : ℤ) : ℝ) : ℂ) * root N k ^ i)]
    exact sum_congr rfl fun i _ => by simp [cf_eq _ i.2]
  rw [h2, Complex.re_sum] at h1
  simp only [Complex.re_ofReal_mul, root_pow_eq, Complex.exp_ofReal_mul_I_re] at h1
  have h3 := sum_symm (h := h)
    (fun i => ((cf (gram P) i : ℤ) : ℝ) * Real.cos (π * (i * (2 * k + 1) : ℕ) / N)) (by omega)
    (fun i h0 hi => by
      have e : π * (((N - i) * (2 * k + 1) : ℕ) : ℝ) / N
          = (π - π * (i * (2 * k + 1) : ℕ) / N) + k * (2 * π) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; field_simp; ring
      rw [← hN, cf_gram_rev P h0 (by omega), e, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
      push_cast; ring)
  rw [← hN, h1, cf_gram_half hN, cf_gram_zero] at h3
  rw [h3, mul_sum]
  simp only [Nat.zero_mul, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, Int.cast_zero]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by ring

/-- Parseval for the Gram element. -/
theorem sum_cf_sq_le (hN : N = 2 * h) (P : ι → Neg ℤ N) {M : ℝ}
    (hM : ∀ k, frobSq P _ (root_pow (N := N) k) ≤ M) :
    2 * ∑ j ∈ Ico 1 h, ((cf (gram P) j : ℤ) : ℝ) ^ 2 ≤ M * nsqV P := by
  have hN0 := NeZero.ne N
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have h1 := sum_norm_emb_sq (gram P)
  have h2 : (nsq (gram P) : ℝ) = ∑ i ∈ range N, ((cf (gram P) i : ℤ) : ℝ) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((cf (gram P) i : ℤ) : ℝ) ^ 2), nsq]
    push_cast; rfl
  have h3 := sum_symm (h := h) (fun i => ((cf (gram P) i : ℤ) : ℝ) ^ 2) (by omega)
    (fun i h0 hi => by rw [← hN, cf_gram_rev P h0 (by omega)]; push_cast; ring)
  rw [← hN, ← h2] at h3
  have h4 : ∑ k ∈ range N, ‖emb _ (root_pow k) (gram P)‖ ^ 2
      ≤ ∑ k ∈ range N, M * frobSq P _ (root_pow k) := sum_le_sum fun k _ => by
    rw [emb_gram, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hM k) (frobSq_nonneg _ _ _)
  rw [← mul_sum, sum_frobSq, h1] at h4
  have h5 : (nsq (gram P) : ℝ) ≤ M * nsqV P := le_of_mul_le_mul_left (by linarith) hNr
  nlinarith [sq_nonneg ((cf (gram P) 0 : ℤ) : ℝ), sq_nonneg ((cf (gram P) h : ℤ) : ℝ)]

/-- Table error: at most `√((h-1) M F2 / 8)`. -/
theorem tabSum_err (hN : N = 2 * h) (P : ι → Neg ℤ N) {κ : ℕ} {T : ℕ → ℤ} (hT : CosTable N κ T)
    {M F2 : ℝ} (hM : ∀ k, frobSq P _ (root_pow (N := N) k) ≤ M) (hF : (nsqV P : ℝ) ≤ F2) (k : ℕ) :
    8 * ((tabSum N h κ T (cf (gram P)) k : ℤ) - 2 ^ κ * frobSq P _ (root_pow k)) ^ 2
      ≤ ((h : ℝ) - 1) * M * F2 := by
  have hN0 := NeZero.ne N
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hM0 : 0 ≤ M := (frobSq_nonneg _ _ _).trans (hM 0)
  set d : ℕ → ℝ := fun j => (T (j * (2 * k + 1) % (2 * N)) : ℝ) -
    2 ^ (κ + 1) * Real.cos (π * (j * (2 * k + 1) % (2 * N) : ℕ) / N) with hd
  have e : ((tabSum N h κ T (cf (gram P)) k : ℤ) : ℝ) - 2 ^ κ * frobSq P _ (root_pow k)
      = ∑ j ∈ Ico 1 h, d j * ((cf (gram P) j : ℤ) : ℝ) := by
    rw [frobSq_eq_cos hN, tabSum, cf_gram_zero, mul_add, mul_sum]
    push_cast [-Nat.cast_mul]
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [hd, cos_mod]; ring
  have hd2 : ∑ j ∈ Ico 1 h, d j ^ 2 ≤ ((h : ℝ) - 1) / 4 := by
    have : ∀ j ∈ Ico 1 h, d j ^ 2 ≤ 1 / 4 := fun j _ => by
      have := hT _ (Nat.mod_lt (j * (2 * k + 1)) (by omega : 0 < 2 * N))
      rw [abs_le] at this
      simp only [hd]; nlinarith [this.1, this.2]
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]; simp; linarith
  have h1 := sum_mul_sq_le_sq_mul_sq (Ico 1 h) d fun j => ((cf (gram P) j : ℤ) : ℝ)
  have h2 := sum_cf_sq_le hN P hM
  have h3 : M * (nsqV P : ℝ) ≤ M * F2 := mul_le_mul_of_nonneg_left hF hM0
  have h4 : 0 ≤ ∑ j ∈ Ico 1 h, ((cf (gram P) j : ℤ) : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [e]
  have h5 := mul_le_mul_of_nonneg_right hd2 h4
  have h6 := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : 0 ≤ (h : ℝ) - 1)
  nlinarith

/-- Self-bounding: if the table sums are at most `bd k`, `2^κ M` bounds `bd k + e`, and `e` covers the table's error at
`M`, then `2^κ G(w_k) ≤ bd k + e`. -/
theorem frobSq_le_of_tabSum (hN : N = 2 * h) (P : ι → Neg ℤ N) {κ : ℕ} {T bd : ℕ → ℤ}
    (hT : CosTable N κ T) {M F2 e : ℤ} (hF : nsqV P ≤ F2)
    (hS : ∀ k < h, tabSum N h κ T (cf (gram P)) k ≤ bd k)
    (he0 : 0 ≤ e) (he : (h - 1) * M * F2 ≤ 8 * e ^ 2) (hMp : 0 < M) (hM0 : e ≤ 2 ^ κ * M)
    (hM : ∀ k < h, bd k + e ≤ 2 ^ κ * M) :
    ∀ k < h, 2 ^ κ * frobSq P _ (root_pow k) ≤ bd k + e := by
  have hN0 := NeZero.ne N
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hFr : (nsqV P : ℝ) ≤ F2 := by exact_mod_cast hF
  have hF0 : (0 : ℝ) ≤ F2 := le_trans (by exact_mod_cast nsqV_nonneg P) hFr
  have her : ((h : ℝ) - 1) * M * F2 ≤ 8 * (e : ℝ) ^ 2 := by exact_mod_cast he
  have he0r : (0 : ℝ) ≤ e := by exact_mod_cast he0
  have hM0r : (e : ℝ) ≤ 2 ^ κ * M := by exact_mod_cast hM0
  have hκ : (0 : ℝ) < 2 ^ κ := by positivity
  obtain ⟨k0, hk0, hmax⟩ := exists_max_image (range h)
    (fun k => frobSq P _ (root_pow (N := N) k)) ⟨0, by simp; omega⟩
  set m := frobSq P _ (root_pow (N := N) k0) with hm
  have hall : ∀ k, frobSq P _ (root_pow (N := N) k) ≤ m := fun k => by
    obtain ⟨k', hk', -, e'⟩ := frobSq_le_of_half hN P (root_pow (N := N) k)
    rw [e']; exact hmax k' (mem_range.2 hk')
  have hmM : m ≤ M := by
    by_contra hlt
    push Not at hlt
    have h1 := tabSum_err hN P hT hall hFr k0
    have h2 : ((tabSum N h κ T (cf (gram P)) k0 : ℤ) : ℝ) + e ≤ 2 ^ κ * M := by
      have := hS k0 (mem_range.1 hk0); have := hM k0 (mem_range.1 hk0)
      exact_mod_cast (by omega : tabSum N h κ T (cf (gram P)) k0 + e ≤ 2 ^ κ * M)
    rw [← hm] at h1
    set D := 2 ^ κ * m - ((tabSum N h κ T (cf (gram P)) k0 : ℤ) : ℝ)
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMp
    have hM0' := hMr.le
    have hx : 0 < 2 ^ κ * (m - M) := mul_pos hκ (by linarith)
    have hD : e + 2 ^ κ * (m - M) ≤ D := by simp only [D]; linarith
    have hD2 : (e + 2 ^ κ * (m - M)) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
    have h1' : 8 * D ^ 2 ≤ ((h : ℝ) - 1) * m * F2 := by simp only [D]; nlinarith
    -- with a = (h-1) F2 / 8: (e + 2^κ (m - M))² ≤ a m, a M ≤ e², e ≤ 2^κ M
    set a := ((h : ℝ) - 1) * F2 / 8 with ha
    have ha0 : 0 ≤ a := by rw [ha]; have : 0 ≤ (h : ℝ) - 1 := by linarith
                           positivity
    have i1 : (e + 2 ^ κ * (m - M)) ^ 2 ≤ a * m := by rw [ha]; linarith
    have i2 : a * M ≤ (e : ℝ) ^ 2 := by rw [ha]; linarith
    set y := m - M with hy
    have hy0 : 0 < y := by linarith
    have hm' : m = M + y := by linarith
    rw [hm'] at i1
    set K : ℝ := 2 ^ κ
    -- hence 2 e K + K² y ≤ a, and multiplying by M contradicts a M ≤ e² ≤ e K M
    have i3 : 2 * e * K + K ^ 2 * y ≤ a := by
      have : y * (2 * e * K + K ^ 2 * y) ≤ y * a := by nlinarith
      exact le_of_mul_le_mul_left this hy0
    have i4 : (2 * e * K + K ^ 2 * y) * M ≤ a * M := mul_le_mul_of_nonneg_right i3 hM0'
    have i5 : (e : ℝ) ^ 2 ≤ e * (K * M) := by nlinarith
    have i6 : 0 < K ^ 2 * y * M := by positivity
    have i7 : 0 ≤ e * (K * M) := by positivity
    nlinarith
  intro k hk
  have h1 := tabSum_err hN P hT (fun k => (hall k).trans hmM) hFr k
  have h2 : ((tabSum N h κ T (cf (gram P)) k : ℤ) : ℝ) ≤ bd k := by exact_mod_cast hS k hk
  have h3 := abs_le_of_sq_le_sq' (by linarith :
    (((tabSum N h κ T (cf (gram P)) k : ℤ) : ℝ) - 2 ^ κ * frobSq P _ (root_pow k)) ^ 2
      ≤ (e : ℝ) ^ 2) he0r
  linarith [h3.1]

end Sylvanite.Math.PkCert
