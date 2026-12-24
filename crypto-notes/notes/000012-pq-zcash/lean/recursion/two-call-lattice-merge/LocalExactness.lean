import Mathlib
/-! Local exactness, for an arbitrary number field. -/
open NumberField Finset
namespace LocalExactness
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- den W = {x in O : x W integral}. -/
def den (W : ι → K) : Ideal (𝓞 K) where
  carrier := {x | ∀ i, ∃ y : 𝓞 K, (y : K) = (x : K) * W i}
  zero_mem' := fun i => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨y, hy⟩ := ha i
    obtain ⟨z, hz⟩ := hb i
    exact ⟨y + z, by simp only [map_add]; linear_combination hy + hz⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨y, hy⟩ := hx i
    exact ⟨c * y, by simp only [smul_eq_mul, map_mul]; linear_combination (c : K) * hy⟩

lemma exists_ne_zero_mem_den (W : ι → K) : ∃ c ∈ den W, c ≠ 0 := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) W
  refine ⟨c, fun i => ?_, nonZeroDivisors.ne_zero c.2⟩
  obtain ⟨y, hy⟩ := hc i
  exact ⟨y, by simpa [Algebra.smul_def] using hy⟩

/-- u ≡ w mod a: x (u - w) lies in a for some x in O prime to a. -/
def CongMod (a : Ideal (𝓞 K)) (u : K) (w : 𝓞 K) : Prop :=
  ∃ x : 𝓞 K, Ideal.span {x} ⊔ a = ⊤ ∧ ∃ t ∈ a, (t : K) = (x : K) * (u - w)

/-- Sanity: if den W is prime to a, every entry has a residue mod a. -/
lemma exists_cong (W : ι → K) (a : Ideal (𝓞 K)) (h : den W ⊔ a = ⊤) (l : ι) :
    ∃ w, CongMod a (W l) w := by
  have h1 : (1 : 𝓞 K) ∈ den W ⊔ a := h ▸ Submodule.mem_top
  obtain ⟨x, hx, s, hs, hxs⟩ := Submodule.mem_sup.mp h1
  obtain ⟨y, hy⟩ := hx l
  refine ⟨y, x, ?_, s * y, a.mul_mem_right _ hs, ?_⟩
  · rw [Ideal.eq_top_iff_one, ← hxs]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self x) hs
  · have : (s : K) = 1 - x := by
      have := congrArg (fun z : 𝓞 K => (z : K)) hxs
      simp only [map_add, map_one] at this
      linear_combination this
    simp only [map_mul]
    linear_combination hy + (y : K) * this

omit [NumberField K] in
/-- Sanity: the residue is unique mod a. -/
lemma cong_unique (a : Ideal (𝓞 K)) (u : K) (w w' : 𝓞 K)
    (h : CongMod a u w) (h' : CongMod a u w') : w - w' ∈ a := by
  obtain ⟨x, hx, t, ht, e⟩ := h
  obtain ⟨x', hx', t', ht', e'⟩ := h'
  have key : x * x' * (w - w') = x * t' - x' * t := by
    apply RingOfIntegers.coe_injective
    simp only [map_sub, map_mul]
    have e1 : algebraMap (𝓞 K) K t = _ := e
    have e2 : algebraMap (𝓞 K) K t' = _ := e'
    rw [e1, e2]; simp only [RingOfIntegers.coe_eq_algebraMap]; ring
  have hm : x * x' * (w - w') ∈ a := key ▸ a.sub_mem (a.mul_mem_left _ ht') (a.mul_mem_left _ ht)
  have canc : ∀ z r : 𝓞 K, Ideal.span {z} ⊔ a = ⊤ → z * r ∈ a → r ∈ a := by
    intro z r hz hr
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {z} ⊔ a := hz ▸ Submodule.mem_top
    obtain ⟨p, hp, s, hs, hps⟩ := Submodule.mem_sup.mp h1
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    have : r = k * (z * r) + s * r := by linear_combination (-r) * hps
    rw [this]; exact a.add_mem (a.mul_mem_left _ hr) (a.mul_mem_right _ hs)
  exact canc _ _ hx' (canc _ _ hx (by rwa [← mul_assoc]))

/-- den.(W_l - w) lies in a. -/
lemma den_mul_mem (W : ι → K) (a : Ideal (𝓞 K)) (l : ι) (w : 𝓞 K) (h : CongMod a (W l) w)
    (y : 𝓞 K) (hy : y ∈ den W) : ∃ t ∈ a, (t : K) = (y : K) * (W l - w) := by
  obtain ⟨x, hx, t, ht, e⟩ := h
  obtain ⟨z, hz⟩ := hy l
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {x} ⊔ a := hx ▸ Submodule.mem_top
  obtain ⟨p, hp, s, hs, hps⟩ := Submodule.mem_sup.mp h1
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  refine ⟨k * y * t + s * (z - y * w), a.add_mem (a.mul_mem_left _ ht) (a.mul_mem_right _ hs), ?_⟩
  have := congrArg (fun z : 𝓞 K => (z : K)) hps
  simp only [map_mul, map_add, map_sub, map_one] at this ⊢
  linear_combination ((y : K) * (W l - w)) * this + (k : K) * y * e + (s : K) * hz

/-- Norm step: a nonzero difference has N(den).|N(W_l - w)| >= N a. -/
lemma norm_step (W : ι → K) (a : Ideal (𝓞 K)) (l : ι) (w : 𝓞 K) (h : CongMod a (W l) w)
    (hne : W l ≠ w) :
    (Ideal.absNorm a : ℚ) ≤ Ideal.absNorm (den W) * |Algebra.norm ℚ (W l - w)| := by
  obtain ⟨c, hc, hc0⟩ := exists_ne_zero_mem_den W
  obtain ⟨e, -, he⟩ := den_mul_mem W a l w h c hc
  have hcK : (c : K) ≠ 0 := by simpa using hc0
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0] at he
    exact (mul_ne_zero hcK (sub_ne_zero.mpr hne)) (by simpa using he.symm)
  have hle : Ideal.span {e} * den W ≤ Ideal.span {c} * a := by
    rw [Ideal.mul_le]
    intro r hr y hy
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨t, ht, hty⟩ := den_mul_mem W a l w h y hy
    have : k * e * y = c * (k * t) := by
      apply RingOfIntegers.coe_injective
      simp only [map_mul]
      have e1 : algebraMap (𝓞 K) K t = _ := hty
      have e2 : algebraMap (𝓞 K) K e = _ := he
      rw [e1, e2]; simp only [RingOfIntegers.coe_eq_algebraMap]; ring
    rw [this]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) (a.mul_mem_left _ ht)
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hnz : Ideal.absNorm (Ideal.span {e} * den W) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.mul_eq_bot, Ideal.span_singleton_eq_bot]
    rintro (h0 | h0)
    · exact he0 h0
    · rw [h0] at hc; exact hc0 hc
  have hle2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd
  simp only [map_mul, Ideal.absNorm_span_singleton] at hle2
  have cast : ∀ z : 𝓞 K, (((Algebra.norm ℤ z).natAbs : ℕ) : ℚ) = |Algebra.norm ℚ (z : K)| := by
    intro z
    rw [← Algebra.coe_norm_int, Nat.cast_natAbs]; push_cast; rfl
  have hq : |Algebra.norm ℚ (c : K)| * Ideal.absNorm a ≤ |Algebra.norm ℚ (e : K)| * Ideal.absNorm (den W) := by
    rw [← cast, ← cast]; exact_mod_cast hle2
  rw [he, map_mul, abs_mul] at hq
  have hpos : 0 < |Algebra.norm ℚ (c : K)| := abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hcK)
  have : |Algebra.norm ℚ (c : K)| * Ideal.absNorm a ≤
      |Algebra.norm ℚ (c : K)| * (Ideal.absNorm (den W) * |Algebra.norm ℚ (W l - w)|) := by
    linarith
  exact le_of_mul_le_mul_left this hpos

/-- Weighted AM-GM with natural weights. -/
lemma amgm {σ : Type*} [Fintype σ] (m : σ → ℕ) (d : ℕ) (hd : 0 < d) (hm : ∑ v, m v = d)
    (z : σ → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∏ v, z v ^ m v ≤ ((1 / d : ℝ) * ∑ v, m v * z v) ^ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun v => (m v : ℝ) / d) z
    (fun v _ => by positivity)
    (by rw [← sum_div, ← Nat.cast_sum, hm]; exact div_self hdR.ne') (fun v _ => hz v)
  have h2 := pow_le_pow_left₀ (prod_nonneg fun v _ => Real.rpow_nonneg (hz v) _) h d
  rw [← prod_pow] at h2
  convert h2 using 2 with v
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hz v)]
    congr 1; field_simp
  · rw [mul_sum]; apply sum_congr rfl; intro v _; ring

/-- |W_v|^2 (Frobenius) at an infinite place. -/
noncomputable def frob2 (W : ι → K) (v : InfinitePlace K) : ℝ := ∑ i, v (W i) ^ 2
/-- |y|^2 = mean of |s y|^2 over all d embeddings; (2/d) sum_v |y_v|^2 when K is totally complex. -/
noncomputable def nrm2 (y : K) : ℝ :=
  (1 / Module.finrank ℚ K : ℝ) * ∑ v : InfinitePlace K, v.mult * v y ^ 2
/-- Square of the height, any signature. -/
noncomputable def heightSq (b : ℝ) (W : ι → K) : ℝ :=
  (Ideal.absNorm (den W) : ℝ) ^ 2 * ∏ v : InfinitePlace K, (1 + frob2 W v / b ^ 2) ^ v.mult

theorem local_exactness_sq (W : ι → K) (a : Ideal (𝓞 K)) (l : ι) (w : 𝓞 K) (b B2 : ℝ) (hb : b ≠ 0)
    (hH : heightSq b W ≤ B2) (h : CongMod a (W l) w)
    (hN : B2 * (b ^ 2 + nrm2 (w : K)) ^ Module.finrank ℚ K < (Ideal.absNorm a : ℝ) ^ 2) :
    W l = w := by
  by_contra hne
  have h1 : (Ideal.absNorm a : ℝ) ≤ Ideal.absNorm (den W) * ∏ v : InfinitePlace K, v (W l - w) ^ v.mult := by
    rw [InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast norm_step W a l w h hne
  have hb2 : 0 < b ^ 2 := by positivity
  have place : ∀ v : InfinitePlace K,
      v (W l - w) ^ 2 ≤ (1 + frob2 W v / b ^ 2) * (b ^ 2 + v (w : K) ^ 2) := by
    intro v
    have t : v (W l - w) ≤ v (W l) + v (w : K) := v.1.sub_le_add _ _
    have t0 : 0 ≤ v (W l - w) := apply_nonneg _ _
    have f : v (W l) ^ 2 ≤ frob2 W v :=
      single_le_sum (f := fun i => v (W i) ^ 2) (fun i _ => sq_nonneg _) (mem_univ l)
    set p := v (W l); set q := v (w : K)
    have cs : (p + q) ^ 2 ≤ (1 + p ^ 2 / b ^ 2) * (b ^ 2 + q ^ 2) := by
      have : (1 + p ^ 2 / b ^ 2) * (b ^ 2 + q ^ 2) - (p + q) ^ 2 = (b - p * q / b) ^ 2 := by
        field_simp; ring
      nlinarith [sq_nonneg (b - p * q / b)]
    calc _ ≤ (p + q) ^ 2 := pow_le_pow_left₀ t0 t 2
      _ ≤ _ := cs
      _ ≤ _ := by gcongr
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdR : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast hd
  have ag := amgm (fun v : InfinitePlace K => v.mult) _ hd InfinitePlace.sum_mult_eq
    (fun v => b ^ 2 + v (w : K) ^ 2) (fun v => by positivity)
  have mean : (1 / Module.finrank ℚ K : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * (b ^ 2 + v (w : K) ^ 2)
      = b ^ 2 + nrm2 (w : K) := by
    simp only [mul_add, sum_add_distrib, nrm2]
    rw [← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    field_simp
  rw [mean] at ag
  have fnn : ∀ v : InfinitePlace K, 0 ≤ 1 + frob2 W v / b ^ 2 := fun v => by
    have : 0 ≤ frob2 W v := sum_nonneg fun i _ => sq_nonneg _
    positivity
  have h2 : (∏ v : InfinitePlace K, v (W l - w) ^ v.mult) ^ 2 ≤
      (∏ v : InfinitePlace K, (1 + frob2 W v / b ^ 2) ^ v.mult) *
        (b ^ 2 + nrm2 (w : K)) ^ Module.finrank ℚ K := by
    calc _ = ∏ v : InfinitePlace K, (v (W l - w) ^ 2) ^ v.mult := by
          rw [← prod_pow]; apply prod_congr rfl; intro v _; ring
      _ ≤ ∏ v : InfinitePlace K, ((1 + frob2 W v / b ^ 2) * (b ^ 2 + v (w : K) ^ 2)) ^ v.mult :=
          prod_le_prod₀ (fun v _ => by positivity)
            (fun v _ => pow_le_pow_left₀ (sq_nonneg _) (place v) _)
      _ = (∏ v : InfinitePlace K, (1 + frob2 W v / b ^ 2) ^ v.mult) *
            ∏ v : InfinitePlace K, (b ^ 2 + v (w : K) ^ 2) ^ v.mult := by
          rw [← prod_mul_distrib]; apply prod_congr rfl; intro v _; rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left ag (prod_nonneg fun v _ => pow_nonneg (fnn v) _)
  have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hnn : 0 ≤ (b ^ 2 + nrm2 (w : K)) ^ Module.finrank ℚ K :=
    le_trans (prod_nonneg fun v _ => by positivity) ag
  have h4 := mul_le_mul_of_nonneg_right hH hnn
  rw [heightSq, mul_assoc] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Ideal.absNorm (den W) : ℝ))
  rw [mul_pow] at h3
  linarith

/-- H_b(W) = N(den W) prod_v (1 + |W_v|^2/b^2) (v over the complex places). -/
noncomputable def height (b : ℝ) (W : ι → K) : ℝ :=
  (Ideal.absNorm (den W) : ℝ) * ∏ v : InfinitePlace K, (1 + frob2 W v / b ^ 2)

/-- Local exactness for every totally complex K of degree d (e.g. Q[X]/(X^d+1)),
with |w|^2 = (2/d) sum_v |w_v|^2. -/
theorem local_exactness [IsTotallyComplex K] (W : ι → K) (a : Ideal (𝓞 K)) (l : ι) (w : 𝓞 K) (b B : ℝ)
    (hb : b ≠ 0) (hH : height b W ≤ B) (h : CongMod a (W l) w)
    (hN : B * (b ^ 2 + (2 / Module.finrank ℚ K : ℝ) * ∑ v : InfinitePlace K, v (w : K) ^ 2)
      ^ (Module.finrank ℚ K / 2) < (Ideal.absNorm a : ℝ)) :
    W l = w := by
  have hm : ∀ v : InfinitePlace K, v.mult = 2 := fun v => IsTotallyComplex.mult_eq v
  have hn : nrm2 (w : K) = (2 / Module.finrank ℚ K : ℝ) * ∑ v : InfinitePlace K, v (w : K) ^ 2 := by
    simp only [nrm2, hm]; rw [← mul_sum]; push_cast; ring
  have hh0 : 0 ≤ height b W := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun v _ => by
    have : 0 ≤ frob2 W v := sum_nonneg fun i _ => sq_nonneg _
    positivity)
  have hd : Module.finrank ℚ K = (Module.finrank ℚ K / 2) * 2 := by
    have := IsTotallyComplex.finrank K; omega
  apply local_exactness_sq W a l w b (B ^ 2) hb _ h
  · rw [hn]
    set X := b ^ 2 + (2 / Module.finrank ℚ K : ℝ) * ∑ v : InfinitePlace K, v (w : K) ^ 2
    have hX : 0 ≤ X := by positivity
    have : X ^ Module.finrank ℚ K = (X ^ (Module.finrank ℚ K / 2)) ^ 2 := by
      rw [← pow_mul, ← hd]
    rw [this, ← mul_pow]
    exact pow_lt_pow_left₀ hN (mul_nonneg (hh0.trans hH) (pow_nonneg hX _)) two_ne_zero
  · have : heightSq b W = height b W ^ 2 := by
      simp only [heightSq, height, hm, mul_pow, prod_pow]
    rw [this]; exact pow_le_pow_left₀ hh0 hH 2

/-- Lemma 1(i), squared: H_b(W)^2 ≤ N(den W)^2 (1 + |W|^2/b^2)^d. -/
theorem heightSq_le (b : ℝ) (W : ι → K) : heightSq b W ≤
    (Ideal.absNorm (den W) : ℝ) ^ 2 * (1 + (∑ i, nrm2 (W i)) / b ^ 2) ^ Module.finrank ℚ K := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hdR : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast hd
  have ag := amgm (fun v : InfinitePlace K => v.mult) _ hd InfinitePlace.sum_mult_eq
    (fun v => 1 + frob2 W v / b ^ 2) (fun v => by
      have : 0 ≤ frob2 W v := sum_nonneg fun i _ => sq_nonneg _
      positivity)
  have mean : (1 / Module.finrank ℚ K : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * (1 + frob2 W v / b ^ 2)
      = 1 + (∑ i, nrm2 (W i)) / b ^ 2 := by
    simp only [mul_add, sum_add_distrib, nrm2, frob2, mul_one, ← mul_div_assoc, ← sum_div, ← mul_sum]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, sum_comm]
    simp only [← mul_sum]
    field_simp
  rw [mean] at ag
  exact mul_le_mul_of_nonneg_left ag (sq_nonneg _)

/-- An integral W has denominator 1. -/
theorem den_integral (M : ι → 𝓞 K) : Ideal.absNorm (den fun i => (M i : K)) = 1 := by
  rw [Ideal.absNorm_eq_one_iff, Ideal.eq_top_iff_one]
  exact fun i => ⟨M i, by simp⟩

#print axioms heightSq_le
#print axioms den_integral
#print axioms local_exactness_sq
#print axioms local_exactness
#print axioms exists_cong
#print axioms cong_unique
end LocalExactness
