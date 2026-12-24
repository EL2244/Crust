import Mathlib
open Polynomial Finset
namespace SubgroupSumTest
variable {K : Type*} [Field K]

/-- H = the m-th roots of unity, listed as powers of a primitive root om. -/
noncomputable def sumH (om : K) (m : ℕ) (f : K[X]) : K := ∑ i ∈ range m, f.eval (om ^ i)

lemma sum_pow {om : K} {m : ℕ} (h : IsPrimitiveRoot om m) (k : ℕ) :
    ∑ i ∈ range m, (om ^ i) ^ k = if m ∣ k then (m : K) else 0 := by
  have e : ∀ i, (om ^ i) ^ k = (om ^ k) ^ i := fun i => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [e]
  split_ifs with hk
  · rw [(h.pow_eq_one_iff_dvd k).2 hk]; simp
  · have h1 : om ^ k ≠ 1 := fun c => hk ((h.pow_eq_one_iff_dvd k).1 c)
    have h2 : (om ^ k) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    have := mul_geom_sum (om ^ k) m
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

/-- sum over H of a polynomial = m * (sum of the coefficients at multiples of m). -/
theorem sumH_coeff {om : K} {m : ℕ} (h : IsPrimitiveRoot om m) (f : K[X]) (N : ℕ)
    (hN : f.natDegree < N) :
    sumH om m f = m * ∑ k ∈ (range N).filter (m ∣ ·), f.coeff k := by
  unfold sumH
  simp_rw [eval_eq_sum_range' hN]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_pow h]
  split_ifs <;> ring

/-- deg f < 3m gives sum_H f = m (f_0 + f_m + f_2m). -/
theorem sumH_three {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) (f : K[X])
    (hf : f.natDegree < 3 * m) :
    sumH om m f = m * (f.coeff 0 + f.coeff m + f.coeff (2 * m)) := by
  rw [sumH_coeff h f _ hf]
  have : (range (3 * m)).filter (m ∣ ·) = {0, m, 2 * m} := by
    ext k
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, c, rfl⟩
      have : c < 3 := by nlinarith
      interval_cases c <;> simp [mul_comm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, dvd_zero _⟩
      · exact ⟨by omega, dvd_rfl⟩
      · exact ⟨by omega, Dvd.intro_left 2 rfl⟩
  rw [this, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]; ring

lemma sumH_low {om : K} {m : ℕ} (h : IsPrimitiveRoot om m) (f : K[X])
    (hf : f.natDegree < m) : sumH om m f = m * f.coeff 0 := by
  rw [sumH_coeff h f _ hf]
  have : (range m).filter (m ∣ ·) = {0} := by
    ext k
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
    · rintro rfl; exact ⟨by omega, dvd_zero _⟩
  rw [this, sum_singleton]

/-- the right side of the sum test -/
noncomputable def rhs (m : ℕ) (kap : K) (p g0 g1 : K[X]) : K[X] :=
  C kap + X ^ (2 * m + 1) * p + (X ^ m - 1) * (g0 + X ^ m * g1)

lemma coeff_zero_of {p : K[X]} {m k : ℕ} (hp : p.degree < m) (hk : m ≤ k) : p.coeff k = 0 :=
  coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast hk))

/-- coefficient of X^(3m) of the right side is top(p) -/
lemma rhs_top {m : ℕ} (hm : 0 < m) (kap : K) {p g0 g1 : K[X]}
    (h0 : g0.degree < m) (h1 : g1.degree < m) :
    (rhs m kap p g0 g1).coeff (3 * m) = p.coeff (m - 1) := by
  have e : rhs m kap p g0 g1 = C kap + X ^ (2 * m + 1) * p + (X ^ m * g0 + X ^ (2*m) * g1)
     - (g0 + X ^ m * g1) := by unfold rhs; ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul', coeff_C]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    coeff_zero_of h0 (k := 3*m-m) (by omega), coeff_zero_of h1 (k := 3*m-2*m) (by omega),
    coeff_zero_of h0 (k := 3*m) (by omega), coeff_zero_of h1 (k := 3*m-m) (by omega),
    show 3 * m - (2 * m + 1) = m - 1 by omega]
  ring

lemma sumH_rhs {om : K} {m : ℕ} (h : IsPrimitiveRoot om m) (kap : K) (p g0 g1 : K[X]) :
    sumH om m (rhs m kap p g0 g1) = sumH om m (C kap + X * p) := by
  unfold sumH rhs
  refine sum_congr rfl fun i _ => ?_
  have : (om ^ i) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  simp [pow_succ, pow_mul', this]

/-- Soundness, polynomial form: if f = rhs and deg f < 3m then top(p)=0 and sum_H f = m kap. -/
theorem sound {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) (kap : K)
    {f p g0 g1 : K[X]} (hp : p.degree < m) (h0 : g0.degree < m) (h1 : g1.degree < m)
    (hf : f.degree < (3 * m : ℕ)) (e : f = rhs m kap p g0 g1) :
    p.coeff (m - 1) = 0 ∧ sumH om m f = m * kap := by
  have top : p.coeff (m - 1) = 0 := by
    rw [← rhs_top hm kap h0 h1, ← e]; exact coeff_zero_of hf le_rfl
  refine ⟨top, ?_⟩
  rw [e, sumH_rhs h, sumH_low h]
  · simp
  · rw [← Nat.le_sub_one_iff_lt hm, natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [coeff_add, coeff_X_mul, coeff_C, ite_eq_right (by omega), zero_add]
    by_cases hk : k = m - 1
    · rw [hk, top]
    · exact coeff_zero_of hp (by omega)

lemma rhs_natDegree {m : ℕ} (hm : 0 < m) (kap : K) {p g0 g1 : K[X]}
    (hp : p.degree < m) (h0 : g0.degree < m) (h1 : g1.degree < m) :
    (rhs m kap p g0 g1).natDegree ≤ 3 * m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have e : rhs m kap p g0 g1 = C kap + X ^ (2 * m + 1) * p + (X ^ m * g0 + X ^ (2*m) * g1)
     - (g0 + X ^ m * g1) := by unfold rhs; ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul', coeff_C]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    coeff_zero_of h0 (k := N-m) (by omega), coeff_zero_of h1 (k := N-2*m) (by omega),
    coeff_zero_of h0 (k := N) (by omega), coeff_zero_of h1 (k := N-m) (by omega),
    coeff_zero_of hp (k := N - (2*m+1)) (by omega)]
  ring

/-- Completeness: deg f < 3m and sum_H f = m kap give p of degree < m - 1 and g0, g1 of degree < m with f = rhs. -/
theorem complete {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) (kap : K) {f : K[X]}
    (hf : f.degree < (3 * m : ℕ)) (hs : sumH om m f = m * kap) :
    ∃ p g0 g1 : K[X], p.degree < (m - 1 : ℕ) ∧ g0.degree < m ∧ g1.degree < m ∧
      f = rhs m kap p g0 g1 := by
  have hX : (X ^ m : K[X]).Monic := monic_X_pow m
  have dX : (X ^ m : K[X]).degree = m := degree_X_pow m
  set a := f %ₘ X ^ m
  set b := (f /ₘ X ^ m) %ₘ X ^ m
  set c := (f /ₘ X ^ m) /ₘ X ^ m
  have ha : a.degree < m := dX ▸ degree_modByMonic_lt f hX
  have hb : b.degree < m := dX ▸ degree_modByMonic_lt _ hX
  have e : f = a + X ^ m * b + X ^ (2 * m) * c := by
    have e1 : a + X ^ m * (f /ₘ X ^ m) = f := modByMonic_add_div f _
    have e2 : b + X ^ m * c = f /ₘ X ^ m := modByMonic_add_div _ _
    rw [← e1, ← e2]; ring
  have co : ∀ k, f.coeff k = a.coeff k + (if m ≤ k then b.coeff (k - m) else 0)
      + (if 2 * m ≤ k then c.coeff (k - 2 * m) else 0) := by
    intro k
    conv_lhs => rw [e]
    simp only [coeff_add, coeff_X_pow_mul']
  have hc : c.degree < m := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    have := co (k + 2 * m)
    rw [coeff_zero_of hf (by omega), coeff_zero_of ha (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), coeff_zero_of hb (by omega), Nat.add_sub_cancel] at this
    simpa using this.symm
  have hm0 : (m : K) ≠ 0 := by
    have : NeZero m := ⟨hm.ne'⟩
    exact (h.neZero' ).out
  have hf' : f.natDegree < 3 * m := by
    by_cases f0 : f = 0
    · rw [f0]; simp; omega
    · exact (natDegree_lt_iff_degree_lt f0).2 hf
  have k0 : (a + b + c).coeff 0 = kap := by
    rw [sumH_three hm h f hf'] at hs
    have hs' := mul_left_cancel₀ hm0 hs
    rw [co 0, co m, co (2 * m), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left le_rfl,
      coeff_zero_of ha le_rfl, coeff_zero_of ha (k := 2 * m) (by omega),
      coeff_zero_of hb (k := 2 * m - m) (by omega)] at hs'
    simpa using hs'
  have hk : (C kap : K[X]).degree < m := lt_of_le_of_lt degree_C_le (by exact_mod_cast hm)
  have hka : (C kap - a).degree < m := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hk ha)
  refine ⟨(a + b + c).divX, C kap - a, C kap - a - b, ?_, hka,
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hka hb), ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_divX, coeff_add, coeff_add, coeff_zero_of ha (by omega), coeff_zero_of hb (by omega),
      coeff_zero_of hc (by omega)]; ring
  · have d := X_mul_divX_add (a + b + c)
    rw [k0] at d
    unfold rhs
    linear_combination e - X ^ (2 * m) * d

lemma cast_ne {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) : (m : K) ≠ 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  exact h.neZero'.out

/-- At degree 3m the test is unsound: X^(3m) passes with kap = 0, and its sum is not 0. -/
theorem sound_fails_at_degree_3m {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) :
    (X ^ (m - 1) : K[X]).degree < m ∧ X ^ (3 * m) = rhs m (0 : K) (X ^ (m - 1)) 0 0 ∧
      sumH om m (X ^ (3 * m)) ≠ m * 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [degree_X_pow]; exact_mod_cast (by omega : m - 1 < m)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [rhs]; ring
  · simp only [sumH, eval_pow, eval_X]
    rw [sum_pow h, ite_eq_left (Dvd.intro_left 3 rfl), mul_zero]
    exact cast_ne hm h

/-- A lane bounds deg p by m only. Without the factor X^(2m), the constant kap + 1 passes as kap. -/
theorem shift_needed_for_lane {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) (kap : K) :
    (X ^ (m - 1) : K[X]).degree < m ∧
      C (kap + 1) = C kap + X * X ^ (m - 1) + (X ^ m - 1) * (-1 + X ^ m * 0) ∧
      sumH om m (C (kap + 1)) ≠ m * kap := by
  refine ⟨?_, ?_, ?_⟩
  · rw [degree_X_pow]; exact_mod_cast (by omega : m - 1 < m)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp; ring
  · simp [sumH, cast_ne hm h]

open scoped RatFunc
/-- Sig: sum over x in H of the constant Laurent coefficient at x. -/
noncomputable def Sig (om : K) (m : ℕ) (rho : RatFunc K) : K :=
  ∑ i ∈ range m, (algebraMap (RatFunc K) (LaurentSeries K) (RatFunc.laurent (om ^ i) rho)).coeff 0

theorem Sig_add (om : K) (m : ℕ) (a b : RatFunc K) : Sig om m (a + b) = Sig om m a + Sig om m b := by
  simp [Sig, sum_add_distrib]

theorem Sig_poly (om : K) (m : ℕ) (f : K[X]) : Sig om m (algebraMap _ _ f) = sumH om m f := by
  refine sum_congr rfl fun i _ => ?_
  rw [RatFunc.laurent_algebraMap]
  have := RatFunc.coe_coe (taylor (om ^ i) f)
  erw [← this]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, coeff_coe,
    taylor_coeff_zero]

theorem Sig_C_mul (om : K) (m : ℕ) (c : K) (a : RatFunc K) :
    Sig om m (RatFunc.C c * a) = c * Sig om m a := by
  unfold Sig
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : algebraMap (RatFunc K) (LaurentSeries K) (RatFunc.C c) = HahnSeries.C c := by
    have := RatFunc.coe_coe (C c : K[X])
    rw [← RatFunc.algebraMap_C]
    erw [← this]
    simp
  rw [map_mul, map_mul, RatFunc.laurent_C, this, HahnSeries.C_mul_eq_smul]
  simp

theorem Sig_three {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) (f : K[X]) (hf : f.degree < (3 * m : ℕ)) :
    Sig om m (algebraMap _ _ f) = m * (f.coeff 0 + f.coeff m + f.coeff (2 * m)) := by
  rw [Sig_poly, sumH_three hm h f]
  by_cases f0 : f = 0
  · rw [f0]; simp; omega
  · exact (natDegree_lt_iff_degree_lt f0).2 hf

/-- Sig is the sum of the values for a rational function with no pole on H. -/
theorem Sig_no_pole (om : K) (m : ℕ) (N D : K[X]) (hD : ∀ i < m, D.eval (om ^ i) ≠ 0) :
    Sig om m (algebraMap _ _ N / algebraMap _ _ D) = ∑ i ∈ range m, N.eval (om ^ i) / D.eval (om ^ i) := by
  refine sum_congr rfl fun i hi => ?_
  have d0 := hD i (mem_range.1 hi)
  generalize om ^ i = x at d0
  have c0 : PowerSeries.constantCoeff (taylor x D : PowerSeries K) ≠ 0 := by
    rwa [constantCoeff_coe, taylor_coeff_zero]
  have ne : HahnSeries.ofPowerSeries ℤ K (taylor x D : PowerSeries K) ≠ 0 := fun e =>
    c0 (by rw [HahnSeries.ofPowerSeries_injective (e.trans (map_zero _).symm), map_zero])
  rw [RatFunc.laurent_div, map_div₀]
  erw [← RatFunc.coe_coe (taylor x N), ← RatFunc.coe_coe (taylor x D)]
  have : HahnSeries.ofPowerSeries ℤ K (taylor x N : PowerSeries K) / HahnSeries.ofPowerSeries ℤ K (taylor x D : PowerSeries K)
      = HahnSeries.ofPowerSeries ℤ K ((taylor x N : PowerSeries K) * (taylor x D : PowerSeries K)⁻¹) := by
    rw [div_eq_iff ne, ← map_mul, mul_assoc, PowerSeries.inv_mul_cancel _ c0, mul_one]
  rw [this, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_coe,
    constantCoeff_coe, taylor_coeff_zero, taylor_coeff_zero, div_eq_mul_inv]

/-- Points at which D vanishes or N / D meets R are few, unless N = D R. -/
lemma card_waived {N D R : K[X]} (hD : D ≠ 0) (ne : N ≠ D * R) {b : ℕ} (hb : (N - D * R).natDegree ≤ b)
    (S : Finset K) (test : ∀ r ∈ S, D.eval r = 0 ∨ N.eval r / D.eval r = R.eval r) :
    S.card ≤ D.natDegree + b := by
  have n0 := sub_ne_zero.2 ne
  refine (card_le_degree_of_subset_roots (p := D * (N - D * R)) fun r hr => ?_).trans
    (natDegree_mul_le.trans (by omega))
  rw [mem_roots (mul_ne_zero hD n0), IsRoot, eval_mul, eval_sub, eval_mul]
  by_cases z : D.eval r = 0
  · rw [z, zero_mul]
  · rw [← (test r hr).resolve_left z, mul_div_cancel₀ _ z, sub_self, mul_zero]

/-- The test with (V3) and (V4), waived where D vanishes: a false sum passes at few points. -/
theorem sent_bad_points {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) {C0 : K} {N D f : K[X]}
    (hD : D ≠ 0) (hN : N.degree < D.degree + (3 * m : ℕ)) (hf : f.degree < (3 * m : ℕ))
    (V3 : m * (f.coeff 0 + f.coeff m + f.coeff (2 * m)) = C0)
    (false_sum : Sig om m (algebraMap _ _ N / algebraMap _ _ D) ≠ C0)
    (S : Finset K) (V4 : ∀ r ∈ S, D.eval r = 0 ∨ N.eval r / D.eval r = f.eval r) :
    S.card ≤ D.natDegree + (D.natDegree + 3 * m - 1) := by
  have ne : N ≠ D * f := fun e => false_sum (by
    rw [e, map_mul, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hD), Sig_three hm h f hf, V3])
  refine card_waived hD ne (Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt (sub_ne_zero.2 ne)).2 ?_)) S V4
  refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [degree_eq_natDegree hD] at hN; exact_mod_cast hN
  · rw [degree_mul, degree_eq_natDegree hD, Nat.cast_add]
    exact WithBot.add_lt_add_left (by simp) hf

/-- The test of Proposition 15, waived where D vanishes: a false sum passes at few points. -/
theorem late_bad_points {om : K} {m : ℕ} (hm : 0 < m) (h : IsPrimitiveRoot om m) {C0 : K} {N D p g0 g1 : K[X]}
    (hD : D ≠ 0) (hN : N.degree < D.degree + (3 * m : ℕ))
    (hp : p.degree < m) (h0 : g0.degree < m) (h1 : g1.degree < m)
    (false_sum : Sig om m (algebraMap _ _ N / algebraMap _ _ D) ≠ C0)
    (S : Finset K) (test : ∀ r ∈ S, D.eval r = 0 ∨ N.eval r / D.eval r = (rhs m (C0 / m) p g0 g1).eval r) :
    S.card ≤ D.natDegree + (D.natDegree + 3 * m) := by
  have hr := rhs_natDegree hm (C0 / m) hp h0 h1
  have ne : N ≠ D * rhs m (C0 / m) p g0 g1 := fun e => false_sum (by
    have s := (sound hm h (C0 / m) hp h0 h1 (by rw [e, degree_mul] at hN; exact lt_of_add_lt_add_left hN) rfl).2
    rw [e, map_mul, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hD), Sig_poly, s,
      mul_div_cancel₀ _ (cast_ne hm h)])
  refine card_waived hD ne ((natDegree_sub_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))) S test
  apply natDegree_le_of_degree_le
  rw [degree_eq_natDegree hD] at hN
  exact_mod_cast hN.le
end SubgroupSumTest
#print axioms SubgroupSumTest.Sig_add
#print axioms SubgroupSumTest.Sig_C_mul
#print axioms SubgroupSumTest.Sig_poly
#print axioms SubgroupSumTest.Sig_three
#print axioms SubgroupSumTest.Sig_no_pole
#print axioms SubgroupSumTest.sent_bad_points
#print axioms SubgroupSumTest.late_bad_points
#print axioms SubgroupSumTest.complete
#print axioms SubgroupSumTest.sound_fails_at_degree_3m
#print axioms SubgroupSumTest.shift_needed_for_lane
