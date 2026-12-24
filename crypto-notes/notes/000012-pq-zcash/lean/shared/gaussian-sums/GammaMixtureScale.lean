import Mathlib
import DiscreteGaussianTails
set_option linter.unusedSectionVars false
open Real

namespace GaussianCoinWalk
open MeasureTheory Set
noncomputable def h (k : ℕ) (S θ : ℝ) : ℝ := θ^k * exp (-(S * θ))
theorem h_int (k : ℕ) (S : ℝ) (hS : 0 < S) : ∫ θ in Ioi 0, h k S θ = k.factorial * (1 / S)^(k+1) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ) + 1) (r := S) (by positivity) hS
  rw [Real.Gamma_nat_eq_factorial, show (k:ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, rpow_natCast] at this
  rw [mul_comm, ← this]; simp [h]
theorem h_itg (k : ℕ) (S : ℝ) (hS : 0 < S) : IntegrableOn (h k S) (Ioi 0) := by
  by_contra c
  have := h_int k S hS
  rw [integral_undef c] at this
  exact absurd this (ne_of_lt (by positivity))
theorem h_nn (k : ℕ) (S θ : ℝ) (hθ : 0 ≤ θ) : 0 ≤ h k S θ := by unfold h; positivity

theorem piece (k : ℕ) (S K : ℝ) (hS : 0 < S) (hK : 0 ≤ K) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (φ φ' F : ℝ → ℝ) (d : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x) (inj : InjOn φ s) (im : φ '' s ⊆ t) (t0 : t ⊆ Ioi 0)
    (Fi : IntegrableOn F s) (le : ∀ x ∈ s, F x ≤ K * (|φ' x| * h k S (φ x))) : ∫ x in s, F x ≤ K * ∫ x in t, h k S x := by
  have it := (h_itg k S hS).mono_set t0
  have i2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs d inj (h k S)).1 (it.mono_set im)
  refine (setIntegral_mono_on Fi (i2.const_mul K) hs le).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [← integral_image_eq_integral_abs_deriv_smul hs d inj]
  exact setIntegral_mono_set it ((ae_restrict_iff' ht).2 (.of_forall fun x hx => h_nn _ _ _ (t0 hx).le)) im.eventuallyLE

/-- Inverse moment bound by a Gamma mixture and the change of scale θ ↦ θ/(1+min(θv,X)); the moment order is k+1. -/
theorem core {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k u : ℕ) (hu : 2 * (k + 1) + 2 ≤ u)
    (b N v X K : ℝ) (hb : 0 < b) (hN : 0 ≤ N) (hv : 0 < v) (hX : 0 < X) (hK : 0 ≤ K)
    (N' : Ω → ℝ) (m : Measurable N') (n0 : ∀ ω, 0 ≤ N' ω)
    (mgf : ∀ θ, 0 < θ → θ * v ≤ X → ∫ ω, exp (-(θ * N' ω)) ∂P ≤ K * ((1 / √(1 + θ * v))^u * exp (-(θ / (1 + θ * v) * N)))) :
    ∫ ω, (1 / (b + N' ω))^(k+1) ∂P ≤ K * ((1 / (b + N))^(k+1) + if N ≤ X * b then 0 else (1 / √(1 + X))^u * (1 / b)^(k+1)) := by
  have f0 : (0:ℝ) < k.factorial := by positivity
  have S0 : 0 < b + N := by positivity
  have ip : Integrable (Function.uncurry fun θ ω => h k (b + N' ω) θ) ((volume.restrict (Ioi 0)).prod P) := by
    refine ((h_itg k b hb).integrable.comp_fst P).mono' (Measurable.aestronglyMeasurable (by unfold h Function.uncurry; fun_prop)) ?_
    have : ∀ᵐ p ∂((volume.restrict (Ioi (0:ℝ))).prod P), p.1 ∈ Ioi 0 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [this] with p hp
    have hp' : 0 ≤ p.1 := le_of_lt hp
    rw [Function.uncurry, Real.norm_of_nonneg (h_nn _ _ _ hp')]
    unfold h; gcongr; linarith [n0 p.2]
  set M := fun θ => ∫ ω, exp (-(θ * N' ω)) ∂P with hM
  have Fe : ∀ θ, ∫ ω, h k (b + N' ω) θ ∂P = h k b θ * M θ := fun θ => by
    rw [hM, ← integral_const_mul]; congr 1; ext ω; rw [h, h, mul_assoc, ← exp_add]; congr 2; ring
  have sw := integral_integral_swap ip
  have Fi : IntegrableOn (fun θ => h k b θ * M θ) (Ioi 0) := by
    have := ip.integral_prod_left; simp only [Function.uncurry, Fe] at this; exact this
  simp only [Fe, h_int k _ (add_pos_of_pos_of_nonneg hb (n0 _)), integral_const_mul] at sw
  set c := X / v with hc
  have c0 : 0 < c := by positivity
  have cv : c * v = X := by rw [hc]; field_simp
  set τ := c / (1 + X) with hτ
  have τ0 : 0 < τ := by positivity
  have sp : ∀ (a : ℝ) (f : ℝ → ℝ), 0 < a → IntegrableOn f (Ioi 0) → ∫ x in Ioi 0, f x = (∫ x in Ioc 0 a, f x) + ∫ x in Ioi a, f x :=
    fun a f ha i => by
      rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi (i.mono_set Ioc_subset_Ioi_self)
        (i.mono_set (Ioi_subset_Ioi ha.le)), Ioc_union_Ioi_eq_Ioi ha.le]
  have rt : ∀ x : ℝ, 0 ≤ x → (1 / √(1 + x))^u ≤ (1 / (1 + x))^(k+2) := fun x hx => by
    have : 1 ≤ √(1 + x) := one_le_sqrt.2 (by linarith)
    refine (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact this) (show 2 * (k + 2) ≤ u by omega)).trans (le_of_eq ?_)
    rw [pow_mul, div_pow, sq_sqrt (by linarith), one_pow]
  have p1 : ∫ θ in Ioc 0 c, h k b θ * M θ ≤ K * ∫ x in Ioc 0 τ, h k (b + N) x := by
    refine piece k _ K S0 hK _ _ measurableSet_Ioc measurableSet_Ioc (fun θ => θ / (1 + θ * v)) (fun θ => (1 / (1 + θ * v))^2) _
      (fun x hx => ?_) (fun x hx y hy e => ?_) ?_ Ioc_subset_Ioi_self (Fi.mono_set Ioc_subset_Ioi_self) fun x hx => ?_
    · have x0 := hx.1
      have := (hasDerivAt_id x).div (((hasDerivAt_id x).mul_const v).const_add 1) (show 1 + x * v ≠ 0 by positivity)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; field_simp; ring
    · have x0 := hx.1; have y0 := hy.1
      simp only at e
      rw [div_eq_div_iff (by positivity) (by positivity)] at e; linarith
    · rintro _ ⟨x, ⟨x0, x1⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      rw [hτ, div_le_div_iff₀ (by positivity) (by positivity), ← cv]; linarith
    · obtain ⟨x0, x1⟩ := hx
      have a := mgf x x0 (by rw [← cv]; gcongr)
      have w : 0 ≤ x * v := by positivity
      have e : exp (-(b * x)) ≤ exp (-(b * (x / (1 + x * v)))) := by
        gcongr; exact div_le_self x0.le (by linarith)
      calc h k b x * M x ≤ (x^k * exp (-(b * (x / (1 + x * v))))) * (K * ((1 / (1 + x * v))^(k+2) * exp (-(x / (1 + x * v) * N)))) := by
            refine mul_le_mul (by unfold h; gcongr) (a.trans (by gcongr; exact rt _ w)) (integral_nonneg fun _ => (exp_pos _).le) (by positivity)
        _ = _ := by
            rw [abs_of_nonneg (by positivity), h, show -((b + N) * (x / (1 + x * v))) = -(b * (x / (1 + x * v))) + -(x / (1 + x * v) * N) by ring, exp_add,
              show (x / (1 + x * v))^k = x^k * (1 / (1 + x * v))^k by rw [← mul_pow, mul_one_div]]; ring
  have Mb : ∀ x, c < x → h k b x * M x ≤ K * ((1 / √(1 + X))^u * h k b x) := fun x hx => by
    have a := mgf c c0 cv.le
    rw [cv] at a
    have : M x ≤ ∫ ω, exp (-(c * N' ω)) ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
        (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun ω => ?_)) (.of_forall fun ω => ?_)
      · rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]; nlinarith [n0 ω]
      · exact exp_le_exp.2 (by nlinarith [n0 ω])
    have e : exp (-(c / (1 + X) * N)) ≤ 1 := exp_le_one_iff.2 (by have : 0 ≤ c / (1 + X) * N := by positivity
                                                                  linarith)
    calc _ ≤ h k b x * (K * ((1 / √(1 + X))^u * 1)) :=
          mul_le_mul_of_nonneg_left (this.trans (a.trans (by gcongr))) (h_nn _ _ _ (by linarith))
      _ = _ := by ring
  have t2 : 0 ≤ ∫ x in Ioi τ, h k (b + N) x := setIntegral_nonneg measurableSet_Ioi fun x hx => h_nn _ _ _ (τ0.le.trans (le_of_lt hx))
  have tot := sp τ _ τ0 (h_itg k _ S0)
  rw [h_int k _ S0] at tot
  rw [sp c _ c0 Fi] at sw
  refine le_of_mul_le_mul_left ?_ f0
  rw [← sw]
  split_ifs with hh
  · have p2 : ∫ θ in Ioi c, h k b θ * M θ ≤ K * ∫ x in Ioi τ, h k (b + N) x := by
      refine piece k _ K S0 hK _ _ measurableSet_Ioi measurableSet_Ioi (fun θ => θ / (1 + X)) (fun _ => 1 / (1 + X)) _
        (fun x _ => ((hasDerivAt_id x).div_const _).hasDerivWithinAt) (fun x _ y _ e => ?_) ?_ (Ioi_subset_Ioi τ0.le)
        (Fi.mono_set (Ioi_subset_Ioi c0.le)) fun x hx => (Mb x hx).trans (mul_le_mul_of_nonneg_left ?_ hK)
      · simp only at e; field_simp at e; exact e
      · rintro _ ⟨x, hx, rfl⟩; exact div_lt_div_of_pos_right (mem_Ioi.1 hx) (show 0 < 1 + X by positivity)
      · have x0 : 0 < x := c0.trans hx
        have e : exp (-(b * x)) ≤ exp (-((b + N) * (x / (1 + X)))) := by
          rw [exp_le_exp, neg_le_neg_iff, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
        have r2 : (1 / √(1 + X))^u ≤ (1 / (1 + X))^(k+1) := (rt X hX.le).trans
          (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith) (by omega))
        calc _ ≤ (1 / (1 + X))^(k+1) * (x^k * exp (-((b + N) * (x / (1 + X))))) := by unfold h; gcongr
          _ = _ := by
            rw [abs_of_nonneg (by positivity), h, show (x / (1 + X))^k = x^k * (1 / (1 + X))^k by rw [← mul_pow, mul_one_div]]; ring
    calc _ ≤ K * ((∫ x in Ioc 0 τ, h k (b + N) x) + ∫ x in Ioi τ, h k (b + N) x) := by linarith
      _ = _ := by rw [← tot]; ring
  · have p2 : ∫ θ in Ioi c, h k b θ * M θ ≤ (K * (1 / √(1 + X))^u) * ∫ x in Ioi 0, h k b x :=
      piece k _ _ hb (by positivity) _ _ measurableSet_Ioi measurableSet_Ioi id (fun _ => 1) _
        (fun x _ => (hasDerivAt_id x).hasDerivWithinAt) (injOn_id _) (by rw [image_id]; exact Ioi_subset_Ioi c0.le) subset_rfl
        (Fi.mono_set (Ioi_subset_Ioi c0.le)) fun x hx => (Mb x hx).trans (le_of_eq (by simp [mul_assoc]))
    rw [h_int k b hb] at p2
    have := mul_nonneg hK t2
    calc _ ≤ K * ((∫ x in Ioc 0 τ, h k (b + N) x) + ∫ x in Ioi τ, h k (b + N) x) + (K * (1 / √(1 + X))^u) * (k.factorial * (1 / b)^(k+1)) := by linarith
      _ = _ := by rw [← tot]; ring

open IntegerGaussian
theorem Z0 (a : ℝ) (ha : 0 < a) : √a * Z a 0 = 1 + eps a := by
  have := Real.tsum_exp_neg_mul_int_sq ha
  have s := sqrt_pos.2 ha
  rw [(sm a ha).tsum_eq_add_tsum_ite 0, ← sqrt_eq_rpow] at this
  simp only [Z, w, sub_zero, this, eps]; field_simp; simp
theorem eps_nn (a : ℝ) : 0 ≤ eps a := tsum_nonneg fun n => by positivity
theorem Z0_pos (a : ℝ) (ha : 0 < a) : 0 < Z a 0 := by
  have := Z0 a ha; have := eps_nn a; have := sqrt_pos.2 ha
  by_contra c; nlinarith
theorem w_sum (a c : ℝ) (ha : 0 < a) (h : eps a < 1) : Summable fun n : ℤ => w a c n := by
  by_contra s
  have := smooth a c ha
  rw [Z, tsum_eq_zero_of_not_summable s] at this; norm_num at this; linarith
theorem ratio (a a' c ε : ℝ) (ha : 0 < a) (ha' : 0 < a') (h : eps a' ≤ ε) : Z a' c / Z a 0 ≤ (1 + ε) * (√a / √a') := by
  have s := sqrt_pos.2 ha'
  have := (abs_le.1 (smooth a' c ha')).2
  rw [← mul_div_assoc, div_le_div_iff₀ (Z0_pos a ha) s, mul_assoc, Z0 a ha]
  nlinarith [eps_nn a, eps_nn a']

/-- μ is the discrete Gaussian D_(Z,s), a = 1/s² -/
def IsDG (a : ℝ) (μ : Measure ℤ) : Prop := ∀ n, μ {n} = ENNReal.ofReal (D a 0 n)
theorem D_nn (a c : ℝ) (n : ℤ) : 0 ≤ D a c n := div_nonneg (exp_pos _).le (tsum_nonneg fun _ => (exp_pos _).le)
theorem exists_DG (a : ℝ) (ha : 0 < a) (h : eps a < 1) : ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ IsDG a μ := by
  have s : HasSum (fun n => D a 0 n) 1 := by
    have := (w_sum a 0 ha h).hasSum.div_const (Z a 0)
    rwa [show (∑' n : ℤ, w a 0 n) / Z a 0 = 1 from div_self (Z0_pos a ha).ne'] at this
  let p : PMF ℤ := ⟨fun n => ENNReal.ofReal (D a 0 n), by
    have := ENNReal.ofReal_tsum_of_nonneg (D_nn a 0) s.summable
    rw [s.tsum_eq, ENNReal.ofReal_one] at this
    rw [this]; exact ENNReal.summable.hasSum⟩
  exact ⟨p.toMeasure, inferInstance, fun n => p.toMeasure_apply_singleton n trivial⟩

variable {a : ℝ} {μ : Measure ℤ} [IsProbabilityMeasure μ]
theorem int_eq (hμ : IsDG a μ) (f : ℤ → ℝ) (f0 : ∀ n, 0 ≤ f n) (s : Summable fun n => D a 0 n * f n) :
    Integrable f μ ∧ ∫ n, f n ∂μ = ∑' n, D a 0 n * f n := by
  have i : Integrable f μ := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall f0), lintegral_countable']
    simp only [hμ _, ← ENNReal.ofReal_mul (f0 _), mul_comm (f _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (D_nn _ _ _) (f0 n)) s]; exact ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [integral_countable i]
  simp only [Measure.real, hμ _, ENNReal.toReal_ofReal (D_nn _ _ _), smul_eq_mul]

theorem int_w (hμ : IsDG a μ) (f : ℤ → ℝ) (C a' c : ℝ) (ha' : 0 < a') (h : eps a' < 1) (e : ∀ n : ℤ, -π * a * (n - 0)^2 + f n = C + -π * a' * (n - c)^2) :
    Integrable (fun n => exp (f n)) μ ∧ ∫ n, exp (f n) ∂μ = exp C * (Z a' c / Z a 0) := by
  have k : ∀ n, D a 0 n * exp (f n) = exp C / Z a 0 * w a' c n := fun n => by
    rw [D, div_mul_eq_mul_div, div_mul_eq_mul_div, w, w, ← exp_add, ← exp_add, e]
  obtain ⟨i, j⟩ := int_eq hμ (fun n => exp (f n)) (fun _ => (exp_pos _).le) (by simp only [k]; exact (w_sum a' c ha' h).mul_left _)
  refine ⟨i, ?_⟩
  rw [j]; simp only [k, tsum_mul_left]; rw [Z.eq_1 a']; ring

theorem one (hμ : IsDG a μ) (ha : 0 < a) (X ε : ℝ) (hε : eps (a * (1 + X)) ≤ ε) (h1 : ε < 1) (θ y η : ℝ) (h0 : 0 ≤ θ)
    (h : θ * (η^2 / (π * a)) ≤ X) :
    ∫ n : ℤ, exp (-(θ * (y + n * η)^2)) ∂μ ≤ (1 + ε) * (1 / √(1 + θ * (η^2 / (π * a))) * exp (-(θ / (1 + θ * (η^2 / (π * a))) * y^2))) := by
  have := pi_pos
  set x := θ * (η^2 / (π * a)) with hx
  have x0 : 0 ≤ x := by positivity
  have e := (eps_mono (a := a * (1 + x)) (by positivity) (by gcongr)).trans hε
  rw [(int_w hμ _ (-(θ / (1 + x) * y^2)) (a * (1 + x)) (-(θ * y * η) / (π * (a * (1 + x)))) (by positivity) (by linarith) fun n => ?_).2]
  · have r := ratio a (a * (1 + x)) (-(θ * y * η) / (π * (a * (1 + x)))) ε ha (by positivity) e
    have s := sqrt_pos.2 ha
    rw [sqrt_mul ha.le, div_mul_cancel_left₀ s.ne', ← one_div] at r
    nlinarith [mul_le_mul_of_nonneg_left r (exp_pos (-(θ / (1 + x) * y^2))).le]
  · rw [hx]; field_simp; ring

theorem bdd {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ)
    (h : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable f P :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ω => by rw [Real.norm_of_nonneg (h ω).1]; exact (h ω).2)

noncomputable abbrev Pt (μ : Measure ℤ) (t : ℕ) : Measure (Fin t → ℤ) := Measure.pi fun _ => μ
noncomputable abbrev Put (μ : Measure ℤ) (u t : ℕ) : Measure (Fin u → Fin t → ℤ) := Measure.pi fun _ => Pt μ t
noncomputable def var (a : ℝ) {t : ℕ} (η : Fin t → ℝ) : ℝ := (∑ k, η k ^ 2) / (π * a)
theorem e01 (x : ℝ) (h : 0 ≤ x) : 0 ≤ exp (-x) ∧ exp (-x) ≤ 1 := ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩

/-- a set of integers without two neighbours has mass ≤ (1+ε)/2 -/
theorem sparse (hμ : IsDG a μ) (ha : 0 < a) (ε : ℝ) (hε : eps (4 * a) ≤ ε) (h1 : ε < 1) (S : ℤ → Prop) [DecidablePred S]
    (hS : ∀ n, S n → ¬ S (n + 1)) : ∫ n, (if S n then (1:ℝ) else 0) ∂μ ≤ (1 + ε) / 2 := by
  have := pi_pos
  have e1 : eps a < 1 := ((eps_mono ha (by linarith)).trans hε).trans_lt h1
  have sw := w_sum a 0 ha e1
  obtain ⟨b, f, inj, le⟩ : ∃ (b : ℤ) (f : ℤ → ℤ), (∀ n m, S n → S m → f n = f m → n = m) ∧ ∀ n, S n → |2 * f n + b| ≤ |n| := by
    by_cases h0 : S 0
    · have a1 : ∀ n, S n → n ≠ 1 ∧ n ≠ -1 := fun n h => ⟨fun e => hS 0 h0 (by simpa [e] using h), fun e => hS n h (by simpa [e] using h0)⟩
      refine ⟨0, fun n => if 0 ≤ n then n / 2 else (n + 1) / 2, fun n m hn hm e => ?_, fun n _ => ?_⟩
      · have p : m ≠ n + 1 := fun c => hS n hn (c ▸ hm)
        have q : n ≠ m + 1 := fun c => hS m hm (c ▸ hn)
        have := a1 n hn; have := a1 m hm
        simp only at e; split_ifs at e <;> omega
      · simp only [Int.abs_eq_natAbs]; split_ifs <;> omega
    · have a1 : ∀ n, S n → n ≠ 0 := fun n h e => h0 (e ▸ h)
      refine ⟨1, fun n => if 0 ≤ n then (n - 1) / 2 else n / 2, fun n m hn hm e => ?_, fun n hn => ?_⟩
      · have p : m ≠ n + 1 := fun c => hS n hn (c ▸ hm)
        have q : n ≠ m + 1 := fun c => hS m hm (c ▸ hn)
        have := a1 n hn; have := a1 m hm
        simp only at e; split_ifs at e <;> omega
      · have := a1 n hn
        simp only [Int.abs_eq_natAbs]; split_ifs <;> omega
  have k : ∀ n, D a 0 n * (if S n then (1:ℝ) else 0) = ({n | S n}.indicator (fun n : ℤ => w a 0 n) n) / Z a 0 := fun n => by
    by_cases c : S n <;> simp [D, c]
  rw [(int_eq hμ _ (fun n => by positivity) (by simp only [k]; exact (sw.indicator _).div_const _)).2]
  simp only [k, tsum_div_const, ← tsum_subtype]
  have r := ratio a (4 * a) (-(b:ℝ) / 2) ε ha (by positivity) hε
  have s := sqrt_pos.2 ha
  rw [sqrt_mul (by norm_num), show √4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)],
    show √a / (2 * √a) = 1 / 2 by field_simp, mul_one_div] at r
  refine le_trans (div_le_div_of_nonneg_right ?_ (Z0_pos a ha).le) r
  refine Summable.tsum_le_tsum_of_inj (fun n : {n | S n} => f n) (fun n m e => Subtype.ext (inj _ _ n.2 m.2 e))
    (fun _ _ => (exp_pos _).le) (fun n => ?_) (sw.subtype _) (w_sum _ _ (by positivity) (by linarith))
  have h : ((2 * f n + b)^2 : ℤ) ≤ (n:ℤ)^2 := sq_le_sq.2 (le n n.2)
  have h' : (2 * (f n : ℝ) + b)^2 ≤ ((n:ℤ):ℝ)^2 := by exact_mod_cast h
  refine exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left h' (mul_pos this ha).le]
end GaussianCoinWalk
