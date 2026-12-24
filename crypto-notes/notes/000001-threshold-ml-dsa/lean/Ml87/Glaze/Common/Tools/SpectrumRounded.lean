import Ml87.Glaze.Common.Tools.SpectrumMerge
-- A copy of `Common.Tools.SpectrumRounded` at the constants of ML-DSA-87.
/-! # The tilt bound for a rounded sum -/
noncomputable section
namespace Common.Spectrum
open Classical Finset Real Common.Subgaussian
open scoped ENNReal
variable {ι κ β : Type} [Fintype ι] [Fintype κ]

/-- The error of rounding to the nearest integer. -/
def slip (y : ℝ) : ℝ := y - round y
theorem slip_int (z : ℤ) : slip z = 0 := by simp [slip]
theorem slip_mem (y : ℝ) : -(1 / 2) ≤ slip y ∧ slip y < 1 / 2 := by
  unfold slip
  rw [round_eq]
  constructor <;> linarith [Int.floor_le (y + 1 / 2), Int.lt_floor_add_one (y + 1 / 2)]
theorem slip_eq {y e : ℝ} (z : ℤ) (h : y = z + e) (h1 : -(1 / 2) ≤ e) (h2 : e < 1 / 2) : slip y = e := by
  have : round y = z := by rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith
  rw [slip, this]; linarith

/-- The error at `B + p n/q`, from the residue of `n`. -/
theorem slip_step {q m : ℕ} (hq : q = 2 * m + 1) (B : ℝ) (z : ℤ) :
    slip (B + z / q) = (((round (q * B) + z + m) % q : ℤ) - m) / q + slip (q * B) / q := by
  have q0 : (0 : ℝ) < q := by rw [hq]; positivity
  have qz : (0 : ℤ) < q := by exact_mod_cast q0
  have e : (q : ℝ) = 2 * m + 1 := by exact_mod_cast hq
  set N := round (q * B) + z + m
  have r0 : (0 : ℝ) ≤ (N % q : ℤ) := by exact_mod_cast Int.emod_nonneg N qz.ne'
  have r1 : ((N % q : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast Int.emod_lt_of_pos N qz
  have d : ((N % q : ℤ) : ℝ) + q * (N / q : ℤ) = (round (q * B) : ℤ) + z + m := by exact_mod_cast Int.emod_add_mul_ediv N q
  obtain ⟨s0, s1⟩ := slip_mem (q * B)
  refine slip_eq (N / q) ?_ ?_ ?_
  · unfold slip
    field_simp
    rw [mul_comm B]
    linarith
  · rw [← add_div, le_div_iff₀ q0]; linarith
  · rw [← add_div, div_lt_iff₀ q0]; linarith

theorem sum_centred_sq (m : ℕ) : ∑ i ∈ range (2 * m + 1), ((i : ℝ) - m) ^ 2 = m * (m + 1) * (2 * m + 1) / 3 := by
  have h : ∀ (n : ℕ) (c : ℝ), ∑ i ∈ range n, ((i : ℝ) - c) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 - c * n * (n - 1) + n * c ^ 2 := by
    intro n c
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h]; push_cast; ring

/-- A uniform centred residue over `q d`. -/
theorem centred_tilt {q m : ℕ} (hq : q = 2 * m + 1) {d μ : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (small : 2 * μ * (101 / (1200 * d ^ 2)) ≤ 1 / 100)
    (u : ℝ) : ∑ i ∈ range q, exp (-μ * (((i : ℝ) - m) / (q * d)) ^ 2 + u * (((i : ℝ) - m) / (q * d))) ≤
      q * (exp (μ * (1 / 100 + 1 / q ^ 2) / (12 * d ^ 2) + μ ^ 2 / (32 * d ^ 4)) * normalTilt (101 / (1200 * d ^ 2)) μ u) := by
  have q0 : (0 : ℝ) < q := by rw [hq]; positivity
  have e : (q : ℝ) = 2 * m + 1 := by exact_mod_cast hq
  set y : ℕ → ℝ := fun i => ((i : ℝ) - m) / (q * d) with hy
  have flip : ∀ F : ℝ → ℝ, ∑ i ∈ range q, F (-y i) = ∑ i ∈ range q, F (y i) := fun F => by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => congrArg F ?_
    rw [mem_range] at hi
    simp only [y]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← neg_div]
    congr 1
    rw [e]; push_cast; ring
  have even : ∀ G : ℝ → ℝ, (∀ t, G (-t) = G t) → ∑ i ∈ range q, G (y i) * exp (u * y i) = ∑ i ∈ range q, G (y i) * cosh (u * y i) := by
    intro G hG
    have := flip fun t => G t * exp (u * t)
    simp only [hG, mul_neg] at this
    simp only [cosh_eq, mul_div_assoc', mul_add, ← sum_div, sum_add_distrib, this]
    ring
  have cheb : (q : ℝ) * ∑ i ∈ range q, exp (-μ * y i ^ 2) * cosh (u * y i) ≤
      (∑ i ∈ range q, exp (-μ * y i ^ 2)) * ∑ i ∈ range q, cosh (u * y i) := by
    have := AntivaryOn.card_mul_sum_le_sum_mul_sum (s := range q) (f := fun i => exp (-μ * y i ^ 2)) (g := fun i => cosh (u * y i))
      fun i _ j _ h => by
        rw [cosh_lt_cosh, abs_mul, abs_mul] at h
        have := sq_le_sq.2 (lt_of_mul_lt_mul_left h (abs_nonneg u)).le
        exact exp_le_exp.2 (by nlinarith)
    rwa [card_range] at this
  have s1 : ∑ i ∈ range q, cosh (u * y i) ≤ q * exp (u ^ 2 / (24 * d ^ 2)) := by
    have a := even (fun _ => 1) fun _ => rfl
    simp only [one_mul] at a
    rw [← a]
    have b := sum_centred_le hq (u / (q * d))
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (b.trans (le_of_eq ?_))
    · simp only [y]; congr 1; ring
    · congr 2; field_simp
  have s2 : ∑ i ∈ range q, exp (-μ * y i ^ 2) ≤ q * exp (-(μ * (1 - 1 / q ^ 2) / (12 * d ^ 2)) + μ ^ 2 / (32 * d ^ 4)) := by
    have each : ∀ i ∈ range q, exp (-μ * y i ^ 2) ≤ 1 - μ * y i ^ 2 + μ ^ 2 / (32 * d ^ 4) := fun i hi => by
      have hi : (i : ℝ) + 1 ≤ q := by exact_mod_cast mem_range.1 hi
      have b : y i ^ 2 ≤ 1 / (4 * d ^ 2) := by
        simp only [y]
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((i : ℝ) - m) ^ 2 * 4 ≤ q ^ 2 := by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        nlinarith [sq_nonneg d]
      set x := μ * y i ^ 2
      have x0 : 0 ≤ x := by positivity
      have x1 : x ≤ μ / (4 * d ^ 2) := (mul_le_mul_of_nonneg_left b hμ).trans_eq (by ring)
      have x2 : x ^ 2 / 2 ≤ μ ^ 2 / (32 * d ^ 4) := by
        refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ x0 x1 2) zero_le_two).trans_eq ?_
        field_simp; ring
      have x3 : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
        rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
        have := Real.quadratic_le_exp_of_nonneg x0
        have p : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
        nlinarith [mul_le_mul_of_nonneg_left this p, sq_nonneg (x ^ 2)]
      rw [neg_mul]; linarith
    refine (sum_le_sum each).trans ?_
    have sq : ∑ i ∈ range q, y i ^ 2 = q * ((1 - 1 / q ^ 2) / (12 * d ^ 2)) := by
      simp only [y, div_pow, ← sum_div]
      rw [hq, sum_centred_sq]
      push_cast
      field_simp
      ring
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sq, sum_const, card_range, nsmul_eq_mul]
    have := add_one_le_exp (-(μ * (1 - 1 / q ^ 2) / (12 * d ^ 2)) + μ ^ 2 / (32 * d ^ 4))
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left this q0.le)
  set v := 101 / (1200 * d ^ 2) with hv
  have v0 : 0 ≤ v := by positivity
  have p : 0 < 1 + 2 * μ * v := by positivity
  have n1 : exp (-(μ * v)) ≤ (√(1 + 2 * μ * v))⁻¹ := by
    rw [exp_neg]
    refine inv_anti₀ (sqrt_pos.2 p) (sqrt_le_iff.2 ⟨(exp_pos _).le, ?_⟩)
    rw [sq, ← exp_add]; linarith [add_one_le_exp (μ * v + μ * v)]
  have n2 : u ^ 2 / (24 * d ^ 2) ≤ u ^ 2 * v / (2 * (1 + 2 * μ * v)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : v * (24 * d ^ 2) = 101 / 50 := by rw [hv]; field_simp; ring
    nlinarith [sq_nonneg u]
  simp only [exp_add (-μ * _)]
  rw [even (fun t => exp (-μ * t ^ 2)) fun t => by rw [neg_sq]]
  refine le_of_mul_le_mul_left (cheb.trans ((mul_le_mul s2 s1 (sum_nonneg fun _ _ => (cosh_pos _).le) (by positivity)).trans ?_)) q0
  rw [mul_mul_mul_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ q0.le) q0.le
  unfold normalTilt
  rw [← mul_assoc]
  refine mul_le_mul ?_ (exp_le_exp.2 n2) (exp_pos _).le (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left n1 (exp_pos _).le)
  rw [← exp_add]
  congr 1
  rw [hv]; field_simp; ring

/-- The tilt on one class modulo `q`. -/
theorem class_tilt {s μ a : ℝ} (w : ℝ) {q : ℕ} (q0 : 0 < q) (ha : 0 < a) (hμ : 0 ≤ μ) (hs : 0 < s)
    (has : a ^ 2 * q ^ 2 * (1 + 2 * μ * (w ^ 2 * s ^ 2)) ≤ s ^ 2) (x : ℤ) (u : ℝ) :
    ∑' k : ℤ, gauss s 0 (x + q * k) * .ofReal (exp (-μ * (w * (x + q * k : ℤ)) ^ 2 + u * (w * (x + q * k : ℤ)))) ≤
      .ofReal ((1 + Gauss.delta a) / q * normalTilt (w ^ 2 * s ^ 2) μ u) := by
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  set D := 1 + 2 * μ * (w ^ 2 * s ^ 2) with hD
  have D0 : 0 < D := by positivity
  have sD := Real.sqrt_pos.2 D0
  set s' := s / √D with hs'
  have s'0 : 0 < s' := div_pos hs sD
  have sq : s' ^ 2 = s ^ 2 / D := by rw [hs', div_pow, Real.sq_sqrt D0.le]
  have as' : a ≤ s' / q := by
    refine (pow_le_pow_iff_left₀ ha.le (div_pos s'0 qr).le two_ne_zero).1 ?_
    rw [div_pow, sq, div_div, le_div_iff₀ (by positivity)]; linarith
  have t0 := Gauss.theta_pos hs 0
  have key : ∀ z : ℤ, gauss s 0 z * .ofReal (exp (-μ * (w * z) ^ 2 + u * (w * z))) =
      .ofReal (exp (u ^ 2 * (w ^ 2 * s ^ 2) / (2 * D)) / Gauss.theta s 0 * Gauss.rho s' ((z : ℝ) - s' ^ 2 * (u * w))) := by
    intro z
    rw [Gauss.gauss_apply hs.ne', ← ENNReal.ofReal_mul (div_nonneg (Gauss.rho_pos _ _).le t0.le)]
    congr 1
    unfold Gauss.rho
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
    congr 2
    rw [sq]
    field_simp
    rw [hD]
    ring
  have e : ∀ k : ℤ, Gauss.rho s' (((x + q * k : ℤ) : ℝ) - s' ^ 2 * (u * w)) = Gauss.rho (s' / q) (k - (s' ^ 2 * (u * w) - x) / q) :=
    fun k => by rw [← Gauss.rho_mul qr.ne']; congr 1; push_cast; field_simp; ring
  simp_rw [key, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (div_nonneg (exp_pos _).le t0.le) (Gauss.rho_pos _ _).le)
    ((Gauss.summable_rho (div_pos s'0 qr) _).mul_left _), tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  have ht := (Gauss.theta_mem ha as' ((s' ^ 2 * (u * w) - x) / q)).2
  have hl := Gauss.le_theta_zero hs
  rw [show (∑' z : ℤ, Gauss.rho (s' / q) ((z : ℝ) - (s' ^ 2 * (u * w) - x) / q)) =
    Gauss.theta (s' / q) ((s' ^ 2 * (u * w) - x) / q) from rfl]
  unfold normalTilt
  rw [← hD, div_mul_eq_mul_div, mul_div_assoc, mul_comm (exp _), ← mul_assoc ((1 + Gauss.delta a) / q)]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [div_le_iff₀ t0]
  have hp : 0 < √(2 * π) := by positivity
  have hd := Gauss.delta_nonneg a
  calc _ ≤ s' / q * √(2 * π) * (1 + Gauss.delta a) := ht
    _ = (1 + Gauss.delta a) / q * (√D)⁻¹ * (s * √(2 * π)) := by rw [hs']; field_simp
    _ ≤ _ := by gcongr

/-- The variance that one step of rounding adds, on the scale `d`. -/
def stepVar (d : ℝ) : ℝ := 101 / (1200 * d ^ 2)
/-- The logarithm of its factor, without the smoothing error. -/
def stepCost (q d μ : ℝ) : ℝ := μ * (1 / 100 + 1 / q ^ 2) / (12 * d ^ 2) + μ ^ 2 / (32 * d ^ 4)
theorem stepVar_nonneg (d : ℝ) : 0 ≤ stepVar d := by unfold stepVar; positivity
theorem stepCost_mono (q d : ℝ) {μ μ' : ℝ} (h0 : 0 ≤ μ) (h : μ ≤ μ') : stepCost q d μ ≤ stepCost q d μ' := by
  unfold stepCost; gcongr

/-- One step: a Gaussian term, with the part of the error of rounding that it makes uniform. -/
theorem tiltAt_step {q : ℕ} (odd : Odd q) {p : ℤ} (cop : IsCoprime p q) {s μ a d : ℝ} (w B : ℝ) (ha : 0 < a) (hμ : 0 ≤ μ) (hs : 0 < s)
    (hd : 0 < d) (has : a ^ 2 * q ^ 2 * (1 + 2 * μ * (w ^ 2 * s ^ 2)) ≤ s ^ 2) (small : 2 * μ * stepVar d ≤ 1 / 100) :
    TiltAt (gauss s 0) (fun n => w * n + slip (B + p * n / q) / d - slip (q * B) / (q * d)) (w ^ 2 * s ^ 2 + stepVar d) μ
      (.ofReal (exp (Gauss.delta a + stepCost q d μ))) := by
  intro u
  obtain ⟨m, hq⟩ := odd
  have q0 : 0 < q := by omega
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have qz : (0 : ℤ) < q := by exact_mod_cast q0
  have : NeZero q := ⟨q0.ne'⟩
  let res : ℤ → ℕ := fun n => ((round (q * B) + p * n + m) % q).toNat
  let y : ℕ → ℝ := fun i => ((i : ℝ) - m) / (q * d)
  have cast : ∀ n, (res n : ℤ) = (round (q * B) + p * n + m) % q := fun n => Int.toNat_of_nonneg (Int.emod_nonneg _ qz.ne')
  have f : ∀ n : ℤ, w * n + slip (B + p * n / q) / d - slip (q * B) / (q * d) = w * n + y (res n) := fun n => by
    have := slip_step hq B (p * n)
    rw [← cast, Int.cast_mul, Int.cast_natCast] at this
    rw [this]
    simp only [y]
    field_simp
    ring
  have per : ∀ x k : ℤ, res (x + q * k) = res x := fun x k => by
    simp only [res]
    rw [show round (q * B) + p * (x + q * k) + m = round (q * B) + p * x + m + q * (p * k) by ring, Int.add_mul_emod_self_left]
  set v := w ^ 2 * s ^ 2
  have v0 : 0 ≤ v := by positivity
  set μ₁ := μ / (1 + 2 * μ * v)
  set u₁ := u / (1 + 2 * μ * v)
  have μ0 : 0 ≤ μ₁ := by positivity
  have μ1 : μ₁ ≤ μ := div_le_self hμ (by nlinarith [mul_nonneg hμ v0])
  have δ0 := Gauss.delta_nonneg a
  set K := (1 + Gauss.delta a) / q * normalTilt v μ u
  have K0 : 0 ≤ K := mul_nonneg (by positivity) (normalTilt_nonneg _ _ _)
  let H : ℕ → ℝ := fun i => exp (-μ₁ * y i ^ 2 + u₁ * y i)
  have inner : ∀ x : ℤ, ∑' k : ℤ, gauss s 0 (x + q * k) * .ofReal (exp (-μ * (w * (x + q * k : ℤ) + y (res (x + q * k))) ^ 2 +
      u * (w * (x + q * k : ℤ) + y (res (x + q * k))))) ≤ .ofReal (K * H (res x)) := fun x => by
    have e : ∀ n : ℤ, ENNReal.ofReal (exp (-μ * (w * n + y (res x)) ^ 2 + u * (w * n + y (res x)))) =
        .ofReal (exp (-μ * y (res x) ^ 2 + u * y (res x))) * .ofReal (exp (-μ * (w * n) ^ 2 + (u - 2 * μ * y (res x)) * (w * n))) :=
      fun n => by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
    simp only [per, e, mul_left_comm (gauss s 0 _), ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (class_tilt w q0 ha hμ hs has x _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, (normalTilt_step v0 v0 hμ u).1, ← mul_assoc]
  have inj : Set.InjOn (fun c : ℕ => res c) (range q : Set ℕ) := fun c hc c' hc' h => by
    have h : (round (q * B) + p * c + m) % q = (round (q * B) + p * c' + m) % (q : ℤ) := by rw [← cast, ← cast]; exact congrArg _ h
    have h := Int.ModEq.dvd h
    rw [show round (q * B) + p * c' + m - (round (q * B) + p * c + m) = p * (c' - c) by ring] at h
    have h := cop.symm.dvd_of_dvd_mul_left h
    have := mem_range.1 (mem_coe.1 hc)
    have := mem_range.1 (mem_coe.1 hc')
    have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have all : ∑ c ∈ range q, H (res c) ≤ ∑ i ∈ range q, H i := by
    rw [← sum_image (f := H) inj]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => (exp_pos _).le
    obtain ⟨c, -, rfl⟩ := mem_image.1 hi
    have := cast c
    have := Int.emod_lt_of_pos (round (q * B) + p * c + m) qz
    exact mem_range.2 (by omega)
  have unif : ∑ i ∈ range q, H i ≤ q * (exp (stepCost q d μ₁) * normalTilt (stepVar d) μ₁ u₁) := centred_tilt hq hd μ0 ((mul_le_mul_of_nonneg_right (by linarith) (stepVar_nonneg d)).trans small) u₁
  simp only [f]
  unfold mean
  rw [← (Int.divModEquiv q).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
  have form : ∀ (k : ℤ) (c : Fin q), (Int.divModEquiv q).symm (k, c) = (c : ℕ) + q * k := fun k c => by
    simp [Int.divModEquiv]; ring
  simp only [form]
  refine (sum_le_sum fun c _ => inner _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg K0 (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_sum,
    ← sum_range fun c => H (res c)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (all.trans unif) K0).trans ?_)
  rw [← (normalTilt_step v0 (stepVar_nonneg d) hμ u).2, exp_add (Gauss.delta a)]
  have c1 : exp (stepCost q d μ₁) ≤ exp (stepCost q d μ) := exp_le_exp.2 (stepCost_mono _ _ μ0 μ1)
  have c2 : 1 + Gauss.delta a ≤ exp (Gauss.delta a) := (add_comm _ _).trans_le (add_one_le_exp _)
  have n1 := normalTilt_nonneg v μ u
  have n2 := normalTilt_nonneg (stepVar d) μ₁ u₁
  calc _ = (1 + Gauss.delta a) * exp (stepCost q d μ₁) * (normalTilt v μ u * normalTilt (stepVar d) μ₁ u₁) := by
        simp only [K]; field_simp
    _ ≤ _ := by gcongr

/-! ## Many draws -/
variable {P : κ → PMF β} {c : β → ι → ℤ} {wd : κ → ι → ℝ} {l cf : κ → ℝ} {D : ℝ} {μ : ι → ℝ}

/-- Steps of rounding on the draws in a set, from the unit `1/M` on, with the variance and the cost that they add. A step reads the sum of
the draws in `A`, which have one distribution and one weight. -/
inductive Steps (P : κ → PMF β) (c : β → ι → ℤ) (wd : κ → ι → ℝ) (l cf : κ → ℝ) (D : ℝ) (μ : ι → ℝ) :
    Finset κ → ℕ → ℝ → ℝ → Prop
  | done {s} {M : ℕ} : (∀ k ∈ s, ∃ z : ℤ, M * cf k = z) → Steps P c wd l cf D μ s M 0 0
  | step {s A} {M : ℕ} {q : ℕ} {V E w} {p : ℤ} {u e : ι → ℝ} : Disjoint A s → A.Nonempty → Odd q → IsCoprime p q → (∀ i, 0 < u i) →
      (∀ k ∈ A, M * cf k = p / q ∧ l k = w ∧ wd k = u ∧ (P k).map c = Subgaussian.pi fun i => gauss (u i) 0) →
      (∀ i, 2 * μ i * stepVar (M * D) ≤ 1 / 100 ∧ ∃ a, 0 < a ∧ a ^ 2 * q ^ 2 * (1 + 2 * μ i * (w ^ 2 * (#A * u i ^ 2))) ≤ #A * u i ^ 2 ∧
        2 * #A * Gauss.delta (u i / √2) + Gauss.delta a + stepCost q (M * D) (μ i) ≤ e i) →
      Steps P c wd l cf D μ s (M * q) V E → Steps P c wd l cf D μ (A ∪ s) M (stepVar (M * D) + V) (∑ i, e i + E)

omit [Fintype κ] in
theorem Steps.var_nonneg {s M V E} (h : Steps P c wd l cf D μ s M V E) : 0 ≤ V := by
  induction h with
  | done => exact le_rfl
  | step _ _ _ _ _ _ _ _ ih => exact add_nonneg (stepVar_nonneg _) ih

/-- The tilt bound for a sum and the error of rounding a second sum of the same draws. -/
theorem Steps.tilt {C : κ → ℝ≥0∞} {K : ℝ≥0∞} (hD : 0 < D) (hK : ∀ s : Finset κ, ∏ k ∈ s, C k ≤ K)
    (plain : ∀ k, ∀ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i ∧ μ' i ≤ μ i) →
      Tilt (P k) (fun x i => l k * c x i) (fun i => l k ^ 2 * wd k i ^ 2) μ' (C k))
    {s M V E} (h : Steps P c wd l cf D μ s M V E) : 0 < M → ∀ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i ∧ μ' i ≤ μ i) →
    Tilt (Subgaussian.pi P) (fun ω i => ∑ k ∈ s, l k * c (ω k) i + slip (M * ∑ k ∈ s, cf k * c (ω k) i) / (M * D))
      (fun i => ∑ k ∈ s, l k ^ 2 * wd k i ^ 2 + V) μ' (.ofReal (exp E) * K) := by
  induction h with
  | @done s M whole =>
    intro _ μ' hμ
    have := (Tilt.sum (fun k i => by positivity) plain s μ' hμ).mono (hK s)
    rw [exp_zero, ENNReal.ofReal_one, one_mul]
    convert this using 2 with ω i
    · funext i
      choose! z hz using whole
      have : (M : ℝ) * ∑ k ∈ s, cf k * c (ω k) i = (∑ k ∈ s, z k * c (ω k) i : ℤ) := by
        rw [mul_sum]; push_cast
        exact sum_congr rfl fun k hk => by rw [← mul_assoc, hz k hk]
      rw [this, slip_int, zero_div, add_zero, Finset.sum_apply]
    · rw [add_zero, Finset.sum_apply]
  | @step s A M q V E w p u e dis ne odd cop u0 same fit rest ih =>
    intro M0 μ' hμ
    have Mr : (0 : ℝ) < M := by exact_mod_cast M0
    have n0 : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
    have sq : ∀ i, (√(#A : ℝ) * u i) ^ 2 = #A * u i ^ 2 := fun i => by rw [mul_pow, sq_sqrt n0.le]
    have v0 : ∀ i, 0 ≤ w ^ 2 * (√(#A : ℝ) * u i) ^ 2 + stepVar (M * D) := fun i => add_nonneg (by positivity) (stepVar_nonneg _)
    have ih' := ih (Nat.mul_pos M0 odd.pos) (fun i => μ' i / (1 + 2 * μ' i * (w ^ 2 * (√(#A : ℝ) * u i) ^ 2 + stepVar (M * D)))) fun i => by
      have h1 := v0 i
      have h2 := (hμ i).1
      exact ⟨by positivity, (div_le_self h2 (by nlinarith [mul_nonneg h2 h1])).trans (hμ i).2⟩
    let φ (y : κ → β) (n : ι → ℤ) (i : ι) : ℝ :=
      w * n i + ∑ k ∈ s, l k * c (y k) i + slip (M * ∑ k ∈ s, cf k * c (y k) i + p * n i / q) / (M * D)
    have t := Tilt.bind (Q := fun y => (Subgaussian.pi fun i => gauss (√(#A : ℝ) * u i) 0).map (Prod.mk y)) (φ := fun x => φ x.1 x.2)
      (C₁ := .ofReal (exp (∑ i, (e i - 2 * #A * Gauss.delta (u i / √2))))) v0
      (fun i => add_nonneg (sum_nonneg fun _ _ => by positivity) rest.var_nonneg) (fun i => (hμ i).1) (fun y => ?_) ih'
    · intro r
      have t := t r
      simp only [mean_bind, mean_map] at t
      have m := merge (P := P) u0 ne (fun k hk => (same k hk).2.2.2)
        (fun y n => .ofReal (exp (∑ i, (-μ' i * φ y n i ^ 2 + r i * φ y n i)))) fun k hk y b => by
          have other : ∀ j ∈ s, Function.update y k b j = y j := fun j hj =>
            Function.update_of_ne (ne_of_mem_of_not_mem hj (disjoint_left.1 dis hk)) _ _
          have : φ (Function.update y k b) = φ y := funext₂ fun n i => by
            simp only [φ]
            rw [sum_congr rfl fun j hj => by rw [other j hj], sum_congr (s₁ := s) (f := fun j => cf j * c (Function.update y k b j) i) rfl
              fun j hj => by rw [other j hj]]
          rw [this]
      have e1 : ∀ (ω : κ → β) i, ∑ k ∈ A ∪ s, l k * c (ω k) i + slip (M * ∑ k ∈ A ∪ s, cf k * c (ω k) i) / (M * D) =
          φ ω (∑ k ∈ A, c (ω k)) i := fun ω i => by
        simp only [φ, sum_union dis, Finset.sum_apply, Int.cast_sum, mul_add, mul_sum, sum_div]
        rw [sum_congr rfl fun k hk => by rw [(same k hk).2.1], add_comm (∑ k ∈ A, (M : ℝ) * _), sum_congr (s₁ := A)
          (f := fun k => M * (cf k * c (ω k) i)) rfl fun k hk => by rw [← mul_assoc, (same k hk).1, div_mul_eq_mul_div]]
      have e2 : ∀ i, ∑ k ∈ A ∪ s, l k ^ 2 * wd k i ^ 2 + (stepVar (M * D) + V) =
          w ^ 2 * (√(#A : ℝ) * u i) ^ 2 + stepVar (M * D) + (∑ k ∈ s, l k ^ 2 * wd k i ^ 2 + V) := fun i => by
        rw [sum_union dis, sum_congr rfl fun k hk => by rw [(same k hk).2.1, (same k hk).2.2.1], sum_const, sq, nsmul_eq_mul]; ring
      simp only [e1, e2]
      refine m.trans ((mul_le_mul' le_rfl t).trans_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← exp_add, ← exp_add,
        ← sum_add_distrib]
      simp only [add_sub_cancel, Pi.add_apply]
    rw [Tilt.map, ofReal_exp_sum]
    have t := TiltAt.pi (P := fun i => gauss (√(#A : ℝ) * u i) 0) (f := fun i n => w * n + slip (M * ∑ k ∈ s, cf k * c (y k) i + p * n / q) / (M * D) -
      slip (q * (M * ∑ k ∈ s, cf k * c (y k) i)) / (q * (M * D))) (μ := μ') (C := fun i => .ofReal (exp (e i - 2 * #A * Gauss.delta (u i / √2))))
      fun i => by
        obtain ⟨small, a, a0, has, cost⟩ := fit i
        rw [← sq] at has
        refine (tiltAt_step odd cop w _ a0 (hμ i).1 (by have := u0 i; positivity) (mul_pos Mr hD) (le_trans ?_ has) (le_trans ?_ small)).mono
          (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
        · gcongr; exact (hμ i).2
        · exact mul_le_mul_of_nonneg_right (by linarith [(hμ i).2]) (stepVar_nonneg _)
        · linarith [stepCost_mono q (M * D) (hμ i).1 (hμ i).2]
    convert t using 2 with b
    funext i
    simp only [φ]
    push_cast
    rw [show (M : ℝ) * q * ∑ j ∈ s, cf j * c (y j) i = q * (M * ∑ j ∈ s, cf j * c (y j) i) by ring, show (M : ℝ) * q * D = q * (M * D) by ring]
    ring
end Common.Spectrum
