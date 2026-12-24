import Moulin.Proof.Renyi.LpBase

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi.LawGLpSmooth

lemma taylor {f f1 f2 : ℝ → ℝ} {C : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (hb : ∀ t, f2 t ≤ 2 * C) : f 1 ≤ f 0 + f1 0 + C := by
  have g1 : ∀ t, HasDerivAt (fun t => f1 t - 2 * C * t) (f2 t - 2 * C) t := fun t => by
    exact ((h2 t).fun_sub ((hasDerivAt_id' t).const_mul (2 * C))).congr_deriv (by ring)
  have ga : Antitone fun t => f1 t - 2 * C * t :=
    antitone_of_deriv_nonpos (fun t => (g1 t).differentiableAt) fun t => by
      rw [(g1 t).deriv]; linarith [hb t]
  have k1 : ∀ t, HasDerivAt (fun t => f t - f1 0 * t - C * t ^ 2) (f1 t - f1 0 - C * (2 * t)) t :=
    fun t => by
      exact (((h1 t).fun_sub ((hasDerivAt_id' t).const_mul (f1 0))).fun_sub
        ((hasDerivAt_pow 2 t).const_mul C)).congr_deriv (by simp)
  have ka : AntitoneOn (fun t => f t - f1 0 * t - C * t ^ 2) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (k1 t).continuousAt.continuousWithinAt)
      (fun t _ => (k1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(k1 t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have := ga ht0
    simp only at this
    linarith
  have := ka (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only at this
  linarith

lemma eps_step {N N1 N2 : ℝ → ℝ} {r C : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hN : ∀ t, 0 ≤ N t) (h1 : ∀ t, HasDerivAt N (N1 t) t) (h2 : ∀ t, HasDerivAt N1 (N2 t) t)
    (hb : ∀ t, r * N2 t ≤ 2 * C * N t ^ (1 - r)) {e : ℝ} (he : 0 < e) :
    N 1 ^ r ≤ (N 0 + e) ^ r + r * (N 0 + e) ^ (r - 1) * N1 0 + C := by
  have hp : ∀ t, 0 < N t + e := fun t => by linarith [hN t]
  have d1 : ∀ t, HasDerivAt (fun t => (N t + e) ^ r) (r * (N t + e) ^ (r - 1) * N1 t) t := fun t => by
    have := ((h1 t).add_const e).rpow_const (p := r) (Or.inl (hp t).ne')
    convert this using 1; ring
  have d2 : ∀ t, HasDerivAt (fun t => r * (N t + e) ^ (r - 1) * N1 t)
      (r * ((r - 1) * (N t + e) ^ (r - 1 - 1) * N1 t ^ 2) + (N t + e) ^ (r - 1) * (r * N2 t)) t :=
    fun t => by
      have a := ((h1 t).add_const e).rpow_const (p := r - 1) (Or.inl (hp t).ne')
      exact ((a.const_mul r).fun_mul (h2 t)).congr_deriv (by ring)
  have := taylor (C := C) d1 d2 fun t => by
    have a : (r - 1) * (N t + e) ^ (r - 1 - 1) * N1 t ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (hp t).le _)) (sq_nonneg _)
    have b : N t ^ (1 - r) ≤ (N t + e) ^ (1 - r) :=
      Real.rpow_le_rpow (hN t) (by linarith) (by linarith)
    have c : (N t + e) ^ (r - 1) * (N t + e) ^ (1 - r) = 1 := by
      rw [← Real.rpow_add (hp t)]; simp
    have d : (N t + e) ^ (r - 1) * (r * N2 t) ≤ (N t + e) ^ (r - 1) * (2 * C * (N t + e) ^ (1 - r)) :=
      mul_le_mul_of_nonneg_left ((hb t).trans (mul_le_mul_of_nonneg_left b (by linarith)))
        (Real.rpow_nonneg (hp t).le _)
    have e2 : (N t + e) ^ (r - 1) * (2 * C * (N t + e) ^ (1 - r)) = 2 * C := by
      rw [mul_left_comm, c, mul_one]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0.le a]
  have b : N 1 ^ r ≤ (N 1 + e) ^ r := Real.rpow_le_rpow (hN 1) (by linarith) hr0.le
  linarith

lemma real_core {N N1 N2 : ℝ → ℝ} {r C : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hN : ∀ t, 0 ≤ N t) (h1 : ∀ t, HasDerivAt N (N1 t) t) (h2 : ∀ t, HasDerivAt N1 (N2 t) t)
    (hb : ∀ t, r * N2 t ≤ 2 * C * N t ^ (1 - r)) :
    N 1 ^ r ≤ N 0 ^ r + r * N1 0 / N 0 ^ (1 - r) + C := by
  have t0 : Tendsto (fun e : ℝ => N 0 + e) (𝓝[>] 0) (𝓝 (N 0)) := by
    have : Tendsto (fun e : ℝ => N 0 + e) (𝓝 0) (𝓝 (N 0 + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t1 := t0.rpow_const (p := r) (Or.inr hr0.le)
  have t2 : Tendsto (fun e : ℝ => r * (N 0 + e) ^ (r - 1) * N1 0) (𝓝[>] 0)
      (𝓝 (r * N1 0 / N 0 ^ (1 - r))) := by
    rcases (hN 0).eq_or_lt with h | h
    · have : N1 0 = 0 := by
        refine IsLocalMin.hasDerivAt_eq_zero (f := N) ?_ (h1 0)
        exact Eventually.of_forall fun t => by rw [← h]; exact hN t
      simp [this]
    · have := ((t0.rpow_const (p := r - 1) (Or.inl h.ne')).const_mul r).mul_const (N1 0)
      convert this using 2
      rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg h.le]; ring
  refine ge_of_tendsto ((t1.add t2).add_const C) ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact eps_step hr0 hr1 hC hN h1 h2 hb he

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {X Y : α → ℝ}

omit [IsProbabilityMeasure μ] in
lemma allMom_abs {f : α → ℝ} (hf : AllMom μ f) : AllMom μ fun x => |f x| :=
  fun p hp => (hf p hp).abs

noncomputable def M (μ : Measure α) (X Y : α → ℝ) (n k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (X x + t * Y x) ^ n * Y x ^ k ∂μ

lemma mom (hX : AllMom μ X) (hY : AllMom μ Y) (n k : ℕ) (t : ℝ) :
    AllMom μ fun x => (X x + t * Y x) ^ n * Y x ^ k :=
  ((hX.add (hY.const_mul t)).pow n).mul (hY.pow k)

lemma hasDeriv_M (hX : AllMom μ X) (hY : AllMom μ Y) (n k : ℕ) (t : ℝ) :
    HasDerivAt (M μ X Y (n + 1) k) ((n + 1 : ℝ) * M μ X Y n (k + 1) t) t := by
  have hb : Integrable (fun x => (n + 1 : ℝ) * ((|X x| + (|t| + 1) * |Y x|) ^ n * |Y x| ^ (k + 1))) μ :=
    ((mom (allMom_abs hX) (allMom_abs hY) n (k + 1) (|t| + 1)).const_mul _).integrable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t)
    (F := fun s x => (X x + s * Y x) ^ (n + 1) * Y x ^ k)
    (F' := fun s x => (n + 1 : ℝ) * ((X x + s * Y x) ^ n * Y x ^ (k + 1)))
    (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (mom hX hY _ _ s).aesm) (mom hX hY _ _ t).integrable
    ((mom hX hY _ _ t).const_mul _).aesm
    (Eventually.of_forall fun x s hs => ?_) hb
    (Eventually.of_forall fun x s _ => ?_)
  · have h := this.2
    rw [integral_const_mul] at h
    exact h
  · have hs' : |s| ≤ |t| + 1 := by
      have : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have := abs_sub_abs_le_abs_sub s t
      linarith
    have a : |X x + s * Y x| ≤ |X x| + (|t| + 1) * |Y x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    gcongr
  · have a : HasDerivAt (fun s : ℝ => X x + s * Y x) (Y x) s := by
      simpa using ((hasDerivAt_id s).mul_const (Y x)).const_add (X x)
    refine ((a.fun_pow (n + 1)).mul_const (Y x ^ k)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring

lemma holder {Z : α → ℝ} (hZ : AllMom μ Z) (hY : AllMom μ Y) (m : ℕ) :
    ∫ x, Z x ^ (2 * m) * Y x ^ 2 ∂μ ≤
      (∫ x, Z x ^ (2 * (m + 1)) ∂μ) ^ (1 - 1 / (m + 1 : ℝ)) *
        (∫ x, Y x ^ (2 * (m + 1)) ∂μ) ^ (1 / (m + 1 : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : ((m + 1 : ℝ) / m).HolderConjugate (m + 1) := by
    refine ⟨?_, by positivity, by positivity⟩
    field_simp
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hc
    (f := fun x => Z x ^ (2 * m)) (g := fun x => Y x ^ 2)
    (Eventually.of_forall fun x => (even_two_mul m).pow_nonneg _)
    (Eventually.of_forall fun x => sq_nonneg _) ((hZ.pow _).memLp _) ((hY.pow _).memLp _)
  have e1 : ∀ x, (Z x ^ (2 * m)) ^ ((m + 1 : ℝ) / m) = Z x ^ (2 * (m + 1)) := fun x => by
    rw [pow_mul, pow_mul, ← Real.rpow_natCast (Z x ^ 2) m, ← Real.rpow_mul (sq_nonneg _),
      ← Real.rpow_natCast (Z x ^ 2) (m + 1)]
    congr 1; push_cast; field_simp
  have e2 : ∀ x, (Y x ^ 2) ^ (m + 1 : ℝ) = Y x ^ (2 * (m + 1)) := fun x => by
    rw [pow_mul, ← Real.rpow_natCast (Y x ^ 2) (m + 1)]; push_cast; rfl
  simp only [e1, e2] at this
  convert this using 3
  field_simp; ring

omit [IsProbabilityMeasure μ] in
lemma nrm_pow (m k : ℕ) (g : α → ℝ) :
    nrm μ (2 * ((m + 1 : ℕ) : ℝ)) g ^ (2 * k) =
      (∫ x, g x ^ (2 * (m + 1)) ∂μ) ^ ((k : ℝ) / (m + 1)) := by
  have h := nrm_even (μ := μ) (even_two_mul (m + 1)) g
  rw [show (((2 * (m + 1) : ℕ)) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) by push_cast; ring] at h
  rw [h, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun x => (even_two_mul (m + 1)).pow_nonneg _)]
  congr 1; push_cast; field_simp

end Moulin.Proof.Renyi.LawGLpSmooth

namespace Moulin.Proof.Renyi
open Moulin.Proof.Renyi.LawGLpSmooth

theorem smooth : SmoothSpec := by
  intro α _ μ _ q hq X Y hX hY
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  have s2 : ∀ g : α → ℝ, nrm μ (2 * ((m + 1 : ℕ) : ℝ)) g ^ 2 =
      (∫ x, g x ^ (2 * (m + 1)) ∂μ) ^ (1 / (m + 1 : ℝ)) := fun g => by
    simpa using nrm_pow (μ := μ) m 1 g
  set nY := (∫ x, Y x ^ (2 * (m + 1)) ∂μ) ^ (1 / (m + 1 : ℝ)) with hnY
  have hnY0 : 0 ≤ nY :=
    Real.rpow_nonneg (integral_nonneg fun x => (even_two_mul (m + 1)).pow_nonneg _) _
  have hM0 : ∀ t, M μ X Y (2 * m + 1 + 1) 0 t = ∫ x, (X x + t * Y x) ^ (2 * (m + 1)) ∂μ := fun t => by
    simp [M, mul_add]
  have key := real_core (N := M μ X Y (2 * m + 1 + 1) 0)
    (N1 := fun t => ((2 * m + 1 : ℕ) + 1 : ℝ) * M μ X Y (2 * m + 1) 1 t)
    (N2 := fun t => ((2 * m + 1 : ℕ) + 1 : ℝ) * (((2 * m : ℕ) + 1 : ℝ) * M μ X Y (2 * m) 2 t))
    (r := 1 / (m + 1 : ℝ)) (C := (2 * m + 1) * nY) (by positivity)
    (by rw [div_le_one hm]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by positivity)
    (fun t => by
      rw [hM0]; exact integral_nonneg fun x => (even_two_mul (m + 1)).pow_nonneg _)
    (fun t => hasDeriv_M hX hY _ 0 t) (fun t => (hasDeriv_M hX hY _ 1 t).const_mul _)
    (fun t => by
      have := holder (hX.add (hY.const_mul t)) hY m
      rw [hM0]
      have e : 1 / (m + 1 : ℝ) * ((((2 * m + 1 : ℕ) : ℝ) + 1) * ((((2 * m : ℕ) : ℝ) + 1) *
          M μ X Y (2 * m) 2 t)) = 2 * (2 * m + 1) * M μ X Y (2 * m) 2 t := by
        push_cast; field_simp; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (2 * m + 1))
      unfold M
      linarith)
  rw [hM0, hM0] at key
  simp only [one_mul, zero_mul, add_zero] at key
  rw [s2, s2, s2 Y, ← hnY, pairJ, show 2 * (m + 1) - 2 = 2 * m by omega, nrm_pow,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have e1 : (m : ℝ) / (m + 1) = 1 - 1 / (m + 1) := by field_simp; ring
  have e2 : 1 / (m + 1 : ℝ) * ((((2 * m + 1 : ℕ) : ℝ) + 1) * M μ X Y (2 * m + 1) 1 0) =
      2 * ∫ x, X x ^ (2 * m + 1) * Y x ∂μ := by
    simp only [M, zero_mul, add_zero, pow_one]
    push_cast; field_simp; ring
  rw [e2] at key
  rw [e1]
  push_cast
  rw [← mul_div_assoc]
  linarith

end Moulin.Proof.Renyi
