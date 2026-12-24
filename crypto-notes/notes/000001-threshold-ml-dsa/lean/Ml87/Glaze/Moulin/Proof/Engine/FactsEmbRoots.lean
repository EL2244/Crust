import Ml87.Glaze.Moulin.Proof.Engine.FactsDeg
-- A copy of `Moulin.Proof.Engine.FactsEmbRoots`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Facts
open Classical Finset

theorem geom_prim {K : Type*} [Field K] {μ : K} {n : ℕ} (hμ : IsPrimitiveRoot μ n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ k ∈ range n, (μ ^ a * (μ ^ b)⁻¹) ^ k = if a = b then (n : K) else 0 := by
  have h0 : μ ≠ 0 := hμ.ne_zero (by omega)
  split_ifs with hab
  · subst hab; simp [mul_inv_cancel₀ (pow_ne_zero _ h0)]
  · have hz : μ ^ a * (μ ^ b)⁻¹ ≠ 1 := by
      intro h
      have : μ ^ a = μ ^ b := by
        have := congrArg (· * μ ^ b) h
        simpa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0)] using this
      exact hab (hμ.pow_inj ha hb this)
    rw [geom_sum_eq hz, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul,
      hμ.pow_eq_one]
    simp

variable {K : Type*} [Field K] {ω : K} {n : ℕ}

theorem orth (hω : IsPrimitiveRoot (ω ^ 2) n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ k ∈ range n, (ω ^ (2 * k + 1)) ^ a * ((ω ^ (2 * k + 1))⁻¹) ^ b = if a = b then (n : K) else 0 := by
  have h0 : ω ≠ 0 := by
    intro h; subst h; have := hω.ne_zero (by omega); simp at this
  have key : ∀ k, (ω ^ (2 * k + 1)) ^ a * ((ω ^ (2 * k + 1))⁻¹) ^ b =
      (ω ^ a * (ω ^ b)⁻¹) * ((ω ^ 2) ^ a * ((ω ^ 2) ^ b)⁻¹) ^ k := by
    intro k
    have e1 : (ω ^ (2 * k + 1)) ^ a = ω ^ a * ((ω ^ 2) ^ a) ^ k := by ring
    have e2 : (ω ^ (2 * k + 1)) ^ b = ω ^ b * ((ω ^ 2) ^ b) ^ k := by ring
    rw [inv_pow, e1, e2, mul_inv, mul_pow, inv_pow]; ring
  simp_rw [key, ← mul_sum, geom_prim hω ha hb]
  split_ifs with hab
  · subst hab; simp [mul_inv_cancel₀ (pow_ne_zero _ h0)]
  · simp

theorem orth' (hω : IsPrimitiveRoot (ω ^ 2) n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ e ∈ range n, (ω ^ (2 * a + 1)) ^ e * ((ω ^ (2 * b + 1))⁻¹) ^ e = if a = b then (n : K) else 0 := by
  have h0 : ω ≠ 0 := by
    intro h; subst h; have := hω.ne_zero (by omega); simp at this
  have key : ∀ e, (ω ^ (2 * a + 1)) ^ e * ((ω ^ (2 * b + 1))⁻¹) ^ e = ((ω ^ 2) ^ a * ((ω ^ 2) ^ b)⁻¹) ^ e := by
    intro e
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  simp_rw [key]
  exact geom_prim hω ha hb

def omegaC (n : ℕ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (n : ℂ))
theorem rootC_eq (n k : ℕ) : rootC n k = omegaC n ^ (2 * k + 1) := by
  rw [rootC, omegaC, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem prim_sq (hn : n ≠ 0) : IsPrimitiveRoot (omegaC n ^ 2) n := by
  rw [omegaC, ← Complex.exp_nat_mul]
  convert Complex.isPrimitiveRoot_exp n hn using 2
  push_cast; ring
theorem norm_omegaC (hn : n ≠ 0) : ‖omegaC n‖ = 1 := by
  have h := (prim_sq hn).norm'_eq_one hn
  rw [norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
theorem norm_rootC (hn : n ≠ 0) (k : ℕ) : ‖rootC n k‖ = 1 := by
  rw [rootC_eq, norm_pow, norm_omegaC hn, one_pow]
theorem conj_rootC (hn : n ≠ 0) (k : ℕ) : (starRingEnd ℂ) (rootC n k) = (rootC n k)⁻¹ :=
  (Complex.inv_eq_conj (norm_rootC hn k)).symm
theorem omegaC_pow (hn : n ≠ 0) : omegaC n ^ (2 * n) = 1 := by
  rw [pow_mul]; exact (prim_sq hn).pow_eq_one
theorem rootC_pow_n (hn : n ≠ 0) (k : ℕ) : rootC n k ^ n = -1 := by
  rw [rootC, ← Complex.exp_nat_mul]
  have : (n : ℂ) * ((Real.pi : ℂ) * Complex.I * (2 * (k : ℂ) + 1) / (n : ℂ)) =
      (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, mul_one]
theorem rootC_mod (hn : n ≠ 0) (k : ℕ) : rootC n (k % n) = rootC n k := by
  have e : 2 * k + 1 = (2 * (k % n) + 1) + 2 * n * (k / n) := by
    conv_lhs => rw [← Nat.mod_add_div k n]
    ring
  rw [rootC_eq, rootC_eq, e, pow_add _ (2 * (k % n) + 1), pow_mul _ (2 * n), omegaC_pow hn, one_pow, mul_one]
theorem rootC_pair {k} (hk : k < n) : rootC n (n - 1 - k) = (rootC n k)⁻¹ := by
  have hn : n ≠ 0 := by omega
  refine (eq_inv_of_mul_eq_one_left ?_)
  rw [rootC_eq, rootC_eq, ← pow_add, show 2 * (n - 1 - k) + 1 + (2 * k + 1) = 2 * n by omega, omegaC_pow hn]

def valC (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℂ := ∑ i ∈ range n, (f i : ℂ) * rootC n k ^ i
theorem conj_valC (hn : n ≠ 0) (f : ℕ → ℝ) (k : ℕ) :
    (starRingEnd ℂ) (valC n f k) = ∑ i ∈ range n, (f i : ℂ) * (rootC n k)⁻¹ ^ i := by
  simp [valC, map_sum, conj_rootC hn]
theorem parseval_gen (hn : n ≠ 0) (f : ℕ → ℝ) :
    ∑ k ∈ range n, ‖valC n f k‖ ^ 2 = n * ∑ i ∈ range n, f i ^ 2 := by
  apply Complex.ofReal_injective
  have hc : ∀ k, ((‖valC n f k‖ : ℂ)) ^ 2 =
      ∑ a ∈ range n, ∑ b ∈ range n, ((f a : ℂ) * f b) * (rootC n k ^ a * (rootC n k)⁻¹ ^ b) := by
    intro k
    rw [← Complex.mul_conj', conj_valC hn, valC, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : ∀ a ∈ range n, ∑ k ∈ range n, ∑ b ∈ range n, ((f a : ℂ) * f b) * (rootC n k ^ a * (rootC n k)⁻¹ ^ b) =
      (f a : ℂ) ^ 2 * n := by
    intro a ha
    have ha' := mem_range.1 ha
    rw [sum_comm]
    simp_rw [← mul_sum]
    have : ∀ b ∈ range n, ((f a : ℂ) * f b) * ∑ k ∈ range n, rootC n k ^ a * (rootC n k)⁻¹ ^ b =
        if a = b then (f a : ℂ) ^ 2 * n else 0 := by
      intro b hb
      simp_rw [rootC_eq]
      rw [orth (prim_sq hn) ha' (mem_range.1 hb)]
      split_ifs with h
      · subst h; ring
      · ring
    rw [sum_congr rfl this, sum_ite_eq]
    simp [ha]
  push_cast
  simp_rw [hc]
  rw [sum_comm, sum_congr rfl h2, ← sum_mul, mul_comm]
theorem sq_le_half (h2 : 2 ∣ n) (f : ℕ → ℝ) (k : ℕ) : ‖valC n f k‖ ^ 2 ≤ (n / 2 : ℝ) * ∑ i ∈ range n, f i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [valC]
  have hn : n ≠ 0 := by omega
  set k' := k % n with hk'
  have hlt : k' < n := Nat.mod_lt _ hpos
  have e1 : valC n f k = valC n f k' := by simp only [valC, hk', rootC_mod hn]
  have e2 : ‖valC n f (n - 1 - k')‖ = ‖valC n f k'‖ := by
    rw [← RCLike.norm_conj (valC n f k'), conj_valC hn]; simp [valC, rootC_pair hlt]
  have hne : k' ≠ n - 1 - k' := by omega
  have := add_le_sum (f := fun k => ‖valC n f k‖ ^ 2) (fun i _ => by positivity) (mem_range.2 hlt)
    (mem_range.2 (by omega : n - 1 - k' < n)) hne
  rw [parseval_gen hn, e2] at this
  rw [e1]
  nlinarith

def evalAt [NeZero n] {S : Type*} [CommRing S] (α : S) (h : α ^ n = -1) : R n →+* S :=
  AdjoinRoot.lift (Int.castRingHom S) α (by simp [cyc, h])
theorem evalAt_rt [NeZero n] {S : Type*} [CommRing S] {α : S} (h : α ^ n = -1) : evalAt α h (rt n) = α :=
  AdjoinRoot.lift_root _
theorem evalAt_apply [NeZero n] {S : Type*} [CommRing S] {α : S} (h : α ^ n = -1) (x : R n) :
    evalAt α h x = ∑ i ∈ range n, (c x i : S) * α ^ i := by
  conv_lhs => rw [← ofCo_c x, ofCo, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, map_pow, evalAt_rt, zsmul_eq_mul]
theorem sum_dvd_range {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 0 < d) (m : ℕ) (g : ℕ → M) :
    ∑ i ∈ range (d * m), (if d ∣ i then g i else 0) = ∑ e ∈ range m, g (d * e) := by
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun e => d * e) (fun i => i / d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    simp only [mem_filter, mem_range] at he ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left he hd, dvd_mul_right _ _⟩
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    exact Nat.div_lt_of_lt_mul hi.1
  · intro e _; exact Nat.mul_div_cancel_left _ hd
  · intro i hi
    simp only [mem_filter] at hi
    exact Nat.mul_div_cancel' hi.2
end Moulin.Engine.Facts
