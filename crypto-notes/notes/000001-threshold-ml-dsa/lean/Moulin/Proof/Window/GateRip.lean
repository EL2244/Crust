import Moulin.Model.Window.Gate

open scoped BigOperators
open Complex

namespace Moulin.Proof.Window.Rip

noncomputable def ω (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / n)

lemma ω_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (ω n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

lemma ω_ne (n : ℕ) : ω n ≠ 0 := Complex.exp_ne_zero _

lemma norm_ω {n : ℕ} (hn : 0 < n) : ‖ω n‖ = 1 := (ω_prim hn).norm'_eq_one hn.ne'

lemma pow_swap (z : ℂ) (m : ℕ) (t : ℤ) : (z ^ m) ^ t = (z ^ t) ^ m := by
  rw [← zpow_natCast z m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma sum_geom {n : ℕ} (hn : 0 < n) (t : ℤ) :
    ∑ m : Fin n, (ω n ^ t) ^ (m : ℕ) = if (n : ℤ) ∣ t then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => (ω n ^ t) ^ m) n]
  split_ifs with h
  · rw [((ω_prim hn).zpow_eq_one_iff_dvd t).2 h]; simp
  · have hx : ω n ^ t ≠ 1 := fun e => h (((ω_prim hn).zpow_eq_one_iff_dvd t).1 e)
    have hxn : (ω n ^ t) ^ n = 1 := by
      rw [← pow_swap, (ω_prim hn).pow_eq_one, one_zpow]
    have := geom_sum_mul (ω n ^ t) n
    rw [hxn, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hx)

noncomputable def S (n : ℕ) (lam : ℝ) (j : ℤ) : ℝ :=
  ∑ ns : Fin 4 → Fin n, if (∑ a, ((ns a : ℕ) : ℤ)) ≡ j [ZMOD n] then
    Real.exp (lam * ∑ a, ((ns a : ℕ) : ℝ)) else 0

noncomputable def G0 (n : ℕ) (lam : ℝ) : ℝ := ∑ u : Fin n, Real.exp (lam * (u : ℕ))

noncomputable def Gh (n : ℕ) (lam : ℝ) (m : ℕ) : ℂ :=
  ∑ u : Fin n, (ω n ^ m) ^ (u : ℕ) * (Real.exp (lam * (u : ℕ)) : ℂ)

lemma term {n : ℕ} (hn : 0 < n) (lam : ℝ) (j : ℤ) (ns : Fin 4 → Fin n) :
    (n : ℂ) * ((if (∑ a, ((ns a : ℕ) : ℤ)) ≡ j [ZMOD n] then
      Real.exp (lam * ∑ a, ((ns a : ℕ) : ℝ)) else 0 : ℝ) : ℂ) =
      ∑ m : Fin n, (ω n ^ (m : ℕ)) ^ (-j) *
        ∏ a, ((ω n ^ (m : ℕ)) ^ ((ns a : ℕ)) * (Real.exp (lam * ((ns a : ℕ) : ℝ)) : ℂ)) := by
  set t : ℤ := ∑ a, ((ns a : ℕ) : ℤ) with ht
  have he : ∏ a, (Real.exp (lam * ((ns a : ℕ) : ℝ)) : ℂ) =
      (Real.exp (lam * ∑ a, ((ns a : ℕ) : ℝ)) : ℂ) := by
    rw [Finset.mul_sum, Real.exp_sum]; push_cast; rfl
  have key : ∀ m : Fin n, (ω n ^ (m : ℕ)) ^ (-j) *
      ∏ a, ((ω n ^ (m : ℕ)) ^ ((ns a : ℕ)) * (Real.exp (lam * ((ns a : ℕ) : ℝ)) : ℂ)) =
      (ω n ^ (t - j)) ^ (m : ℕ) * (Real.exp (lam * ∑ a, ((ns a : ℕ) : ℝ)) : ℂ) := by
    intro m
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he, ← mul_assoc, ← pow_swap]
    congr 1
    rw [← zpow_natCast (ω n ^ (m : ℕ)) (∑ a, ((ns a : ℕ))), ← zpow_add₀ (pow_ne_zero _ (ω_ne n))]
    congr 1
    rw [ht]; push_cast; ring
  rw [Finset.sum_congr rfl fun m _ => key m, ← Finset.sum_mul, sum_geom hn]
  have hc : t ≡ j [ZMOD n] ↔ (n : ℤ) ∣ t - j := by
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
  by_cases h : t ≡ j [ZMOD n]
  · rw [if_pos h, if_pos (hc.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]; simp

lemma S_fourier {n : ℕ} (hn : 0 < n) (lam : ℝ) (j : ℤ) :
    (n : ℂ) * (S n lam j : ℂ) = ∑ m : Fin n, (ω n ^ (m : ℕ)) ^ (-j) * Gh n lam m ^ 4 := by
  unfold S
  push_cast
  rw [Finset.mul_sum]
  simp_rw [fun ns => term hn lam j ns]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold Gh
  rw [← Fintype.prod_sum (fun (_ : Fin 4) (u : Fin n) =>
    (ω n ^ (m : ℕ)) ^ (u : ℕ) * (Real.exp (lam * (u : ℕ)) : ℂ)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma Gh_zero (n : ℕ) (lam : ℝ) : Gh n lam 0 = (G0 n lam : ℂ) := by
  simp [Gh, G0]

lemma geom_form (n : ℕ) (lam : ℝ) (m : ℕ) :
    Gh n lam m = ∑ u ∈ Finset.range n, ((Real.exp lam : ℂ) * ω n ^ m) ^ u := by
  rw [Gh, ← Fin.sum_univ_eq_sum_range (fun u => ((Real.exp lam : ℂ) * ω n ^ m) ^ u) n]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_pow, mul_comm, ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm (lam : ℝ)]

lemma Gh_mul {n : ℕ} (hn : 0 < n) (lam : ℝ) (m : ℕ) :
    Gh n lam m * ((Real.exp lam : ℂ) * ω n ^ m - 1) = (Real.exp (lam * n) : ℂ) - 1 := by
  rw [geom_form, geom_sum_mul, mul_pow, ← pow_mul, mul_comm m n, pow_mul, (ω_prim hn).pow_eq_one,
    one_pow, mul_one, ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ)]

lemma G0_mul (n : ℕ) (lam : ℝ) : G0 n lam * (Real.exp lam - 1) = Real.exp (lam * n) - 1 := by
  have h : G0 n lam = ∑ u ∈ Finset.range n, Real.exp lam ^ u := by
    rw [G0, ← Fin.sum_univ_eq_sum_range (fun u => Real.exp lam ^ u) n]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Real.exp_nat_mul, mul_comm]
  rw [h, geom_sum_mul, ← Real.exp_nat_mul, mul_comm (n : ℝ)]

lemma G0_nonneg (n : ℕ) (lam : ℝ) : 0 ≤ G0 n lam :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma norm_scale (a : ℝ) (ha : 1 ≤ a) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖ ≤ ‖(a : ℂ) * z - 1‖ := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; linarith
  have hre : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im]
  have key : ‖z - 1‖ ^ 2 ≤ ‖(a : ℂ) * z - 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have key2 : (a * z.re - 1) * (a * z.re - 1) + a * z.im * (a * z.im) -
        ((z.re - 1) * (z.re - 1) + z.im * z.im) = (a - 1) ^ 2 + 2 * ((a - 1) * (1 - z.re)) := by
      linear_combination (a ^ 2 - 1) * h1
    nlinarith [key2, sq_nonneg (a - 1), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hre)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

lemma norm_root_sub_one {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    4 * (min m (n - m) : ℕ) / (n : ℝ) ≤ ‖ω n ^ m - 1‖ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn)
  have hw : ω n ^ m = Complex.exp (I * ((2 * Real.pi * m / n : ℝ) : ℂ)) := by
    rw [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hw, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hx : 2 * Real.pi * m / n / 2 = Real.pi * m / n := by ring
  rw [hx]
  have hsin : 2 * ((min m (n - m) : ℕ) : ℝ) / n ≤ Real.sin (Real.pi * m / n) := by
    rcases le_total m (n - m) with h | h
    · rw [min_eq_left h]
      have h2 : (2 * m : ℝ) ≤ n := by
        have : 2 * m ≤ n := by omega
        exact_mod_cast this
      have hxle : Real.pi * m / n ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hn two_pos]; nlinarith [Real.pi_pos]
      have := Real.mul_le_sin (by positivity) hxle
      calc 2 * (m : ℝ) / n = 2 / Real.pi * (Real.pi * m / n) := by field_simp
        _ ≤ _ := this
    · rw [min_eq_right h]
      have hnm : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hmn.le]
      have h2 : (2 * (n - m : ℕ) : ℝ) ≤ n := by
        have : 2 * (n - m) ≤ n := by omega
        exact_mod_cast this
      have hs : Real.sin (Real.pi * m / n) = Real.sin (Real.pi * (n - m : ℕ) / n) := by
        rw [hnm, ← Real.sin_pi_sub]; congr 1; field_simp
      have hxle : Real.pi * (n - m : ℕ) / n ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hn two_pos]; nlinarith [Real.pi_pos]
      have := Real.mul_le_sin (by positivity) hxle
      rw [hs]
      calc 2 * ((n - m : ℕ) : ℝ) / n = 2 / Real.pi * (Real.pi * (n - m : ℕ) / n) := by field_simp
        _ ≤ _ := this
  have h0 : 0 ≤ 2 * ((min m (n - m) : ℕ) : ℝ) / n := by positivity
  calc 4 * ((min m (n - m) : ℕ) : ℝ) / n = 2 * (2 * ((min m (n - m) : ℕ) : ℝ) / n) := by ring
    _ ≤ |2 * Real.sin (Real.pi * m / n)| := by
        rw [abs_mul, abs_two]; gcongr; exact le_abs.2 (Or.inl hsin)

lemma norm_Gh {n m : ℕ} (hm : 0 < m) (hmn : m < n) {lam : ℝ} (hl : 0 ≤ lam) :
    ‖Gh n lam m‖ ≤ G0 n lam * (Real.exp lam - 1) * n / (4 * (min m (n - m) : ℕ)) := by
  have hn : 0 < n := hm.trans hmn
  have hk : (0 : ℝ) < (min m (n - m) : ℕ) := by
    have : 0 < min m (n - m) := lt_min hm (by omega)
    exact_mod_cast this
  have hlow : 4 * (min m (n - m) : ℕ) / (n : ℝ) ≤ ‖(Real.exp lam : ℂ) * ω n ^ m - 1‖ :=
    (norm_root_sub_one hm hmn).trans (norm_scale _ (Real.one_le_exp hl) _
      (by rw [norm_pow, norm_ω hn, one_pow]))
  have hpos : 0 < 4 * ((min m (n - m) : ℕ) : ℝ) / n := by positivity
  have heq : ‖Gh n lam m‖ * ‖(Real.exp lam : ℂ) * ω n ^ m - 1‖ = G0 n lam * (Real.exp lam - 1) := by
    rw [← norm_mul, Gh_mul hn]
    have : (0 : ℝ) ≤ G0 n lam * (Real.exp lam - 1) :=
      mul_nonneg (G0_nonneg n lam) (sub_nonneg.2 (Real.one_le_exp hl))
    rw [show ((Real.exp (lam * n) : ℂ) - 1) = ((Real.exp (lam * n) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, ← G0_mul, abs_of_nonneg this]
  have hN : 0 < ‖(Real.exp lam : ℂ) * ω n ^ m - 1‖ := hpos.trans_le hlow
  calc ‖Gh n lam m‖ = G0 n lam * (Real.exp lam - 1) / ‖(Real.exp lam : ℂ) * ω n ^ m - 1‖ := by
        rw [← heq, mul_div_assoc, div_self hN.ne', mul_one]
    _ ≤ G0 n lam * (Real.exp lam - 1) / (4 * (min m (n - m) : ℕ) / (n : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg (G0_nonneg n lam) (sub_nonneg.2 (Real.one_le_exp hl)))
          hpos hlow
    _ = _ := by field_simp

noncomputable def F4 (k : ℕ) : ℝ := 1 / (k : ℝ) ^ 4

lemma F4_nonneg (k : ℕ) : 0 ≤ F4 k := by unfold F4; positivity

lemma pi4 : Real.pi ^ 4 / 90 ≤ 4 / 3 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  have : Real.pi ^ 4 ≤ (3.15 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le h.le 4
  norm_num at this ⊢
  linarith

lemma sum_F4 (N : ℕ) : ∑ k ∈ Finset.range N, F4 k ≤ 4 / 3 :=
  (sum_le_hasSum (Finset.range N) (fun k _ => F4_nonneg k) hasSum_zeta_four).trans pi4

lemma sum_F4_rev (n : ℕ) : ∑ m ∈ Finset.range n, F4 (n - m) ≤ 4 / 3 := by
  have h1 : ∑ m ∈ Finset.range n, F4 (n - m) = ∑ j ∈ Finset.range n, F4 (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => F4 (j + 1)) n]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := Finset.mem_range.1 hm
    congr 1; omega
  have h2 : ∑ j ∈ Finset.range n, F4 (j + 1) ≤ ∑ k ∈ Finset.range (n + 1), F4 k := by
    rw [Finset.sum_range_succ' F4 n]
    have : F4 0 = 0 := by simp [F4]
    rw [this, add_zero]
  rw [h1]; exact h2.trans (sum_F4 _)

lemma sum_min {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, F4 (min (m : ℕ) (n - m)) ≤ 2 * (4 / 3) := by
  calc ∑ m ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, F4 (min (m : ℕ) (n - m))
      ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩, (F4 m + F4 (n - m)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rcases le_total (m : ℕ) (n - m) with h | h
        · rw [min_eq_left h]; linarith [F4_nonneg (n - m)]
        · rw [min_eq_right h]; linarith [F4_nonneg m]
    _ ≤ ∑ m : Fin n, (F4 m + F4 (n - m)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun m _ _ => add_nonneg (F4_nonneg _) (F4_nonneg _)
    _ = ∑ m ∈ Finset.range n, F4 m + ∑ m ∈ Finset.range n, F4 (n - m) := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun m => F4 m) n,
          Fin.sum_univ_eq_sum_range (fun m => F4 (n - m)) n]
    _ ≤ 4 / 3 + 4 / 3 := add_le_add (sum_F4 n) (sum_F4_rev n)
    _ = 2 * (4 / 3) := by ring

theorem rippleG {n : ℕ} (hn : 0 < n) {lam : ℝ} (hl : 0 ≤ lam) (j : ℤ) :
    |S n lam j / (n : ℝ) ^ 4 - (G0 n lam / n) ^ 4 / n| ≤
      2 * (4 / 3) * ((Real.exp lam - 1) * n / 4) ^ 4 * ((G0 n lam / n) ^ 4 / n) := by
  set z0 : Fin n := ⟨0, hn⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hF := S_fourier hn lam j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at hF
  have h0 : (ω n ^ (z0 : ℕ)) ^ (-j) * Gh n lam z0 ^ 4 = ((G0 n lam ^ 4 : ℝ) : ℂ) := by
    simp [z0, Gh_zero]
  rw [h0] at hF
  have hdiff : (((n : ℝ) * S n lam j - G0 n lam ^ 4 : ℝ) : ℂ) =
      ∑ m ∈ (Finset.univ : Finset (Fin n)).erase z0, (ω n ^ (m : ℕ)) ^ (-j) * Gh n lam m ^ 4 := by
    push_cast; rw [hF]; push_cast; ring
  have hE : 0 ≤ (Real.exp lam - 1) := sub_nonneg.2 (Real.one_le_exp hl)
  have hbound : |(n : ℝ) * S n lam j - G0 n lam ^ 4| ≤
      (G0 n lam * (Real.exp lam - 1) * n / 4) ^ 4 * (2 * (4 / 3)) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ (Finset.univ : Finset (Fin n)).erase z0, ‖(ω n ^ (m : ℕ)) ^ (-j) * Gh n lam m ^ 4‖
        ≤ ∑ m ∈ (Finset.univ : Finset (Fin n)).erase z0,
            (G0 n lam * (Real.exp lam - 1) * n / 4) ^ 4 * F4 (min (m : ℕ) (n - m)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm0 : 0 < (m : ℕ) := by
            rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
            · exact absurd (Fin.ext h) (Finset.ne_of_mem_erase hm)
            · exact h
          rw [norm_mul, norm_zpow, norm_pow, norm_ω hn, one_pow, one_zpow, one_mul, norm_pow]
          have hG := norm_Gh hm0 m.2 hl
          have hk : (0 : ℝ) < (min (m : ℕ) (n - m) : ℕ) := by
            have : 0 < min (m : ℕ) (n - m) := lt_min hm0 (by omega)
            exact_mod_cast this
          calc ‖Gh n lam m‖ ^ 4 ≤ (G0 n lam * (Real.exp lam - 1) * n / (4 * (min (m : ℕ) (n - m) : ℕ))) ^ 4 :=
                pow_le_pow_left₀ (norm_nonneg _) hG 4
            _ = _ := by unfold F4; field_simp
      _ = (G0 n lam * (Real.exp lam - 1) * n / 4) ^ 4 *
            ∑ m ∈ (Finset.univ : Finset (Fin n)).erase z0, F4 (min (m : ℕ) (n - m)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          exact sum_min hn
  have hrw : S n lam j / (n : ℝ) ^ 4 - (G0 n lam / n) ^ 4 / n =
      ((n : ℝ) * S n lam j - G0 n lam ^ 4) / (n : ℝ) ^ 5 := by
    field_simp
  rw [hrw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 5)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 5)]
  calc |(n : ℝ) * S n lam j - G0 n lam ^ 4| ≤ (G0 n lam * (Real.exp lam - 1) * n / 4) ^ 4 * (2 * (4 / 3)) :=
        hbound
    _ = _ := by field_simp

end Moulin.Proof.Window.Rip

namespace Moulin.Proof.Window

theorem ripple (k : Cst) : Ripple k (ripB k) := by
  intro j
  have hnat : 0 < k.nat := by unfold Cst.nat; linarith [k.α_pos]
  have hl : 0 ≤ k.lam := by unfold Cst.lam; positivity
  have h := Rip.rippleG (n := 2 ^ 31) (by positivity) hl j
  have hU' : ((2 ^ 31 : ℕ) : ℝ) = hU := by unfold hU; norm_num
  have hZ : ((2 ^ 31 : ℕ) : ℤ) = 2 ^ 31 := by norm_num
  have hPsi : Psi k j = Rip.S (2 ^ 31) k.lam j / ((2 ^ 31 : ℕ) : ℝ) ^ 4 := by
    unfold Psi Rip.S; rw [hU', hZ]
  have hfh : fh0 k = (Rip.G0 (2 ^ 31) k.lam / ((2 ^ 31 : ℕ) : ℝ)) ^ 4 := by
    unfold fh0 Rip.G0; rw [hU']
  rw [hPsi, hfh]
  unfold ripB
  rw [← hU']
  exact h

end Moulin.Proof.Window
