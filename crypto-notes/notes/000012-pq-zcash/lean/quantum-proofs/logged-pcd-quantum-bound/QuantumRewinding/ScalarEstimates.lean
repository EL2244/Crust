import Mathlib
/-! Scalar estimates. -/
open Finset Real
noncomputable section
namespace QuantumRewinding

/-- Coefficients of Rot^j on the pair ((1-Y)ιχ, Yιχ), from the start (c, s). -/
def rotc (σ : ℝ) (x : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x
  | j + 1 => ((1 - 2 * σ) * (rotc σ x j).1 - 2 * σ * (rotc σ x j).2,
      2 * (1 - σ) * (rotc σ x j).1 + (1 - 2 * σ) * (rotc σ x j).2)

theorem rotc_trig (θ : ℝ) (j : ℕ) :
    (rotc (sin θ ^ 2) (1, 0) j).1 = cos (2 * j * θ) ∧
    (rotc (sin θ ^ 2) (1, 0) j).2 * sin θ = cos θ * sin (2 * j * θ) := by
  induction j with
  | zero => simp [rotc]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : 2 * ((j + 1 : ℕ) : ℝ) * θ = 2 * j * θ + 2 * θ := by push_cast; ring
    have p := sin_sq_add_cos_sq θ
    rw [e, cos_add, sin_add, cos_two_mul, sin_two_mul]
    simp only [rotc, h1]
    constructor
    · linear_combination (-2 * sin θ) * h2 - 2 * cos (2 * j * θ) * p
    · linear_combination (1 - 2 * sin θ ^ 2) * h2
        - (2 * cos (2 * j * θ) * sin θ + 2 * cos θ * sin (2 * j * θ)) * p

theorem rotc_trig1 (θ : ℝ) (j : ℕ) :
    (rotc (sin θ ^ 2) (1, 1) j).1 * cos θ = cos ((2 * j + 1) * θ) ∧
    (rotc (sin θ ^ 2) (1, 1) j).2 * sin θ = sin ((2 * j + 1) * θ) := by
  induction j with
  | zero => simp [rotc]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
    have p := sin_sq_add_cos_sq θ
    rw [e, cos_add, sin_add, cos_two_mul, sin_two_mul, ← h1, ← h2]
    simp only [rotc]
    constructor
    · linear_combination (-2 * (rotc (sin θ ^ 2) (1, 1) j).1 * cos θ) * p
    · linear_combination (-2 * (rotc (sin θ ^ 2) (1, 1) j).1 * sin θ
        - 2 * (rotc (sin θ ^ 2) (1, 1) j).2 * sin θ) * p

theorem exists_angle {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : ∃ θ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ σ = sin θ ^ 2 := by
  refine ⟨arcsin √σ, arcsin_nonneg.2 (sqrt_nonneg _), arcsin_le_pi_div_two _, ?_⟩
  rw [sin_arcsin (by linarith [sqrt_nonneg σ]) (sqrt_le_one.2 h1), sq_sqrt h0]

/-- Σ_{j=1}^n sin²(2jθ). -/
def ssum (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range n, sin (2 * ((j + 1 : ℕ) : ℝ) * θ) ^ 2

theorem ssum_closed (n : ℕ) (θ : ℝ) :
    4 * sin (2 * θ) * ssum n θ = (2 * n + 1) * sin (2 * θ) - sin ((4 * n + 2) * θ) := by
  induction n with
  | zero => simp [ssum]
  | succ n ih =>
    rw [ssum, sum_range_succ, ← ssum, mul_add, ih]
    set y := 2 * ((n + 1 : ℕ) : ℝ) * θ with hy
    have e1 : (4 * (n : ℝ) + 2) * θ = 2 * y - 2 * θ := by rw [hy]; push_cast; ring
    have e2 : (4 * ((n + 1 : ℕ) : ℝ) + 2) * θ = 2 * y + 2 * θ := by rw [hy]; ring
    rw [e1, e2, sin_sub, sin_add, cos_two_mul y]
    push_cast
    linear_combination (4 * sin (2 * θ)) * sin_sq_add_cos_sq y

theorem ssum_refl (n : ℕ) (θ : ℝ) : ssum n (π / 2 - θ) = ssum n θ := by
  refine sum_congr rfl fun j _ => ?_
  have e : 2 * ((j + 1 : ℕ) : ℝ) * (π / 2 - θ) = ((j + 1 : ℕ) : ℝ) * π - 2 * ((j + 1 : ℕ) : ℝ) * θ := by ring
  rw [e, sin_nat_mul_pi_sub, neg_sq, mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; simp

theorem sq_sum (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ j ∈ range n, ((j + 1 : ℕ) : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]; push_cast at ih ⊢
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

theorem ssum_low (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 4) :
    (n : ℝ) / 4 ≤ ssum n θ ∨ (n : ℝ) ^ 3 * sin θ ^ 2 / 2 ≤ ssum n θ := by
  have pi0 := pi_pos
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : 1 ≤ n * sin (2 * θ)
  · left
    have s0 : 0 < sin (2 * θ) := by
      by_contra hc; push Not at hc; nlinarith
    have e := ssum_closed n θ
    have := sin_le_one ((4 * n + 2) * θ)
    by_contra hc; push Not at hc
    nlinarith
  · right
    push Not at h
    have j1 : 2 / π * (2 * θ) ≤ sin (2 * θ) := mul_le_sin (by linarith) (by linarith)
    have h2 : 2 * n * θ ≤ π / 2 := by
      have a : n * (2 / π * (2 * θ)) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left j1 n0) h.le
      have b : n * (2 / π * (2 * θ)) = (2 * n * θ) / (π / 2) := by field_simp
      rw [b, div_le_one (by positivity)] at a; exact a
    have s0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have s1 : sin θ ≤ θ := sin_le h0
    have pi2 : 3 / 2 ≤ (4 / π) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith [pi_lt_d2]
    calc (n : ℝ) ^ 3 * sin θ ^ 2 / 2 = 3 / 2 * sin θ ^ 2 * ((n : ℝ) ^ 3 / 3) := by ring
      _ ≤ (4 / π) ^ 2 * sin θ ^ 2 * ∑ j ∈ range n, ((j + 1 : ℕ) : ℝ) ^ 2 := by
          gcongr; exact sq_sum n
      _ = ∑ j ∈ range n, (4 / π * sin θ * ((j + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ ssum n θ := by
          refine sum_le_sum fun j hj => ?_
          have jn : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.1 hj
          have j0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have j2 : 2 / π * (2 * ((j + 1 : ℕ) : ℝ) * θ) ≤ sin (2 * ((j + 1 : ℕ) : ℝ) * θ) :=
            mul_le_sin (by positivity) (le_trans (by gcongr) h2)
          refine pow_le_pow_left₀ (by positivity) (le_trans ?_ j2) 2
          calc 4 / π * sin θ * ((j + 1 : ℕ) : ℝ) ≤ 4 / π * θ * ((j + 1 : ℕ) : ℝ) := by gcongr
            _ = _ := by ring

theorem bern {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) (C : ℕ) : (1 - g) ^ C * (1 + C * g) ≤ 1 := by
  induction C with
  | zero => simp
  | succ C ih =>
    have p : 0 ≤ (1 - g) ^ C := pow_nonneg (by linarith) C
    have c : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have : (1 - g) * (1 + (C + 1) * g) ≤ 1 + C * g := by nlinarith [mul_nonneg c (mul_nonneg h0 h0)]
    calc _ = (1 - g) ^ C * ((1 - g) * (1 + (C + 1) * g)) := by push_cast; ring
      _ ≤ (1 - g) ^ C * (1 + C * g) := by gcongr
      _ ≤ 1 := ih

/-- Chance that one round of Search stays outside Y: the mean of cos²(2jθ), j = 1..n. -/
def miss (n : ℕ) (σ : ℝ) : ℝ := (∑ j ∈ range n, (rotc σ (1, 0) (j + 1)).1 ^ 2) / n

theorem miss_eq {n : ℕ} (hn : 0 < n) (θ : ℝ) : miss n (sin θ ^ 2) = 1 - ssum n θ / n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  rw [miss, ssum, eq_sub_iff_add_eq, ← add_div, ← sum_add_distrib, div_eq_one_iff_eq n0]
  rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun j _ => by rw [(rotc_trig θ (j + 1)).1, cos_sq_add_sin_sq]]
  simp
theorem miss_nonneg (n : ℕ) (σ : ℝ) : 0 ≤ miss n σ := by unfold miss; positivity

/-- The failure of Search on an eigenvalue σ. -/
theorem search_scalar {n C : ℕ} {τ σ : ℝ} (hτ : 0 < τ) (hn : 2 ≤ (n : ℝ) ^ 2 * C * τ)
    (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : (1 - σ) * miss n σ ^ C ≤ τ / (τ + σ) + (3 / 4) ^ C := by
  have npos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; norm_num at hn
    · exact e
  have n0 : (0 : ℝ) < n := by positivity
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 h1
  have m0 := miss_nonneg n (sin θ ^ 2)
  have hm := miss_eq npos θ
  set σ := sin θ ^ 2 with hσ
  set g := ssum n θ / n with hg
  have g0 : 0 ≤ g := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) n0.le
  have g1 : g ≤ 1 := by linarith
  have F0 : 0 ≤ τ / (τ + σ) := by positivity
  have p0 : 0 ≤ (1 - g) ^ C := pow_nonneg (by linarith) C
  rw [hm]
  have key : ∀ σ' : ℝ, 0 ≤ σ' → (1 - σ) * (τ + σ) ≤ τ + σ' →
      ((n : ℝ) / 4 ≤ ssum n θ ∨ (n : ℝ) ^ 3 * σ' / 2 ≤ ssum n θ) →
      (1 - σ) * (1 - g) ^ C ≤ τ / (τ + σ) + (3 / 4) ^ C := by
    intro σ' s0 hs h
    rcases h with h | h
    · have : 1 / 4 ≤ g := by rw [hg, le_div_iff₀ n0]; linarith
      have : (1 - g) ^ C ≤ (3 / 4) ^ C := pow_le_pow_left₀ (by linarith) (by linarith) C
      nlinarith
    · have a : (n : ℝ) ^ 2 * σ' / 2 ≤ g := by rw [hg, le_div_iff₀ n0]; linarith
      have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have b : σ' ≤ C * g * τ := by
        calc σ' = 2 * σ' / 2 := by ring
          _ ≤ ((n : ℝ) ^ 2 * C * τ) * σ' / 2 := by gcongr
          _ = C * ((n : ℝ) ^ 2 * σ' / 2) * τ := by ring
          _ ≤ _ := by gcongr
      have d := bern g0 g1 C
      have e : (1 - g) ^ C * (τ + σ') ≤ τ := by
        calc _ ≤ (1 - g) ^ C * (τ + C * g * τ) := by gcongr
          _ = ((1 - g) ^ C * (1 + C * g)) * τ := by ring
          _ ≤ 1 * τ := by gcongr
          _ = τ := one_mul τ
      have f : (1 - σ) * (1 - g) ^ C ≤ τ / (τ + σ) := by
        rw [le_div_iff₀ (by positivity)]
        calc _ = (1 - g) ^ C * ((1 - σ) * (τ + σ)) := by ring
          _ ≤ (1 - g) ^ C * (τ + σ') := by gcongr
          _ ≤ τ := e
      have : (0 : ℝ) ≤ (3 / 4) ^ C := by positivity
      linarith
  by_cases hθ : θ ≤ π / 4
  · exact key σ h0 (by nlinarith) (ssum_low n t0 hθ)
  · push Not at hθ
    have := ssum_low n (θ := π / 2 - θ) (by linarith) (by linarith)
    rw [ssum_refl, sin_pi_div_two_sub, cos_sq', ← hσ] at this
    exact key (1 - σ) (by linarith) (by nlinarith) this

/-- n = ⌈√(2/Cτ)⌉ is large enough. -/
theorem search_n {C : ℕ} (hC : 1 ≤ C) {τ : ℝ} (hτ : 0 < τ) :
    2 ≤ ((⌈√(2 / (C * τ))⌉₊ : ℕ) : ℝ) ^ 2 * C * τ := by
  have c0 : (0 : ℝ) < C := by positivity
  have h := Nat.le_ceil √(2 / (C * τ))
  have h2 : 2 / (C * τ) ≤ ((⌈√(2 / (C * τ))⌉₊ : ℕ) : ℝ) ^ 2 := by
    rw [← sq_sqrt (show 0 ≤ 2 / (C * τ) by positivity)]
    rw [sq_sqrt (show 0 ≤ 2 / (C * τ) by positivity)]
    nth_rw 1 [← sq_sqrt (show 0 ≤ 2 / (C * τ) by positivity)]
    gcongr
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

/-- Acceptance of Test on an eigenvalue σ. -/
def testp (μ : ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  ((∑ j ∈ range n, μ ^ j * (rotc σ (1, 1) j).1) ^ 2 * (1 - σ)
    + (∑ j ∈ range n, μ ^ j * (rotc σ (1, 1) j).2) ^ 2 * σ) / (∑ j ∈ range n, μ ^ j) ^ 2

theorem test_closed (μ θ : ℝ) (n : ℕ) :
    ((∑ j ∈ range n, μ ^ j * cos ((2 * j + 1) * θ)) ^ 2 + (∑ j ∈ range n, μ ^ j * sin ((2 * j + 1) * θ)) ^ 2)
      * ((1 - μ) ^ 2 + 4 * μ * sin θ ^ 2) = (1 - μ ^ n) ^ 2 + 4 * μ ^ n * sin (n * θ) ^ 2 := by
  have p := sin_sq_add_cos_sq θ
  have key : ∀ m : ℕ,
      (∑ j ∈ range m, μ ^ j * cos ((2 * j + 1) * θ)) * ((1 - μ) * cos θ)
        + (∑ j ∈ range m, μ ^ j * sin ((2 * j + 1) * θ)) * ((1 + μ) * sin θ) = 1 - μ ^ m * cos (2 * m * θ) ∧
      (∑ j ∈ range m, μ ^ j * sin ((2 * j + 1) * θ)) * ((1 - μ) * cos θ)
        - (∑ j ∈ range m, μ ^ j * cos ((2 * j + 1) * θ)) * ((1 + μ) * sin θ) = - (μ ^ m * sin (2 * m * θ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      set y := (2 * (m : ℝ) + 1) * θ with hy
      have e1 : 2 * (m : ℝ) * θ = y - θ := by rw [hy]; ring
      have e2 : 2 * ((m + 1 : ℕ) : ℝ) * θ = y + θ := by rw [hy]; push_cast; ring
      rw [e1, cos_sub] at h1
      rw [e1, sin_sub] at h2
      rw [sum_range_succ, sum_range_succ, e2, cos_add, sin_add, ← hy, pow_succ]
      constructor
      · linear_combination h1
      · linear_combination h2
  obtain ⟨h1, h2⟩ := key n
  have e : 2 * (n : ℝ) * θ = 2 * (n * θ) := by ring
  have p2 := sin_sq_add_cos_sq (2 * (n * θ))
  have p3 : cos (2 * (n * θ)) = 1 - 2 * sin (n * θ) ^ 2 := by
    rw [cos_two_mul]; linear_combination 2 * sin_sq_add_cos_sq (n * θ)
  rw [e] at h1 h2
  set a := ∑ j ∈ range n, μ ^ j * cos ((2 * j + 1) * θ)
  set b := ∑ j ∈ range n, μ ^ j * sin ((2 * j + 1) * θ)
  calc _ = (a * ((1 - μ) * cos θ) + b * ((1 + μ) * sin θ)) ^ 2
        + (b * ((1 - μ) * cos θ) - a * ((1 + μ) * sin θ)) ^ 2 := by
        linear_combination (-(a ^ 2 + b ^ 2) * (1 - μ) ^ 2) * p
    _ = _ := by rw [h1, h2]; linear_combination (μ ^ n) ^ 2 * p2 - 2 * μ ^ n * p3

theorem exp_five : exp (-5) ≤ 1 / 140 := by
  rw [exp_neg, one_div]
  refine inv_anti₀ (by norm_num) ?_
  have h := exp_one_gt_d9
  have : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  calc (140 : ℝ) ≤ 2.7 ^ 5 := by norm_num
    _ ≤ _ := by gcongr; linarith

theorem test_scalar {μ τ σ : ℝ} {n : ℕ} (hτ : 0 < τ) (m0 : 0 < μ) (m1 : μ < 1)
    (hμ : (1 - μ) ^ 2 = 4 * μ * τ) (hn : μ ^ n ≤ exp (-5)) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    τ / (τ + σ) ≤ testp μ n σ ∧ testp μ n σ ≤ 1.03 * (τ / (τ + σ)) := by
  obtain ⟨θ, -, -, rfl⟩ := exists_angle h0 h1
  have c := test_closed μ θ n
  have geo : (∑ j ∈ range n, μ ^ j) * (1 - μ) = 1 - μ ^ n := geom_sum_mul_neg μ n
  have u0 : 0 < μ ^ n := by positivity
  have u1 : μ ^ n ≤ 1 / 140 := hn.trans exp_five
  have e1 : (∑ j ∈ range n, μ ^ j * (rotc (sin θ ^ 2) (1, 1) j).1) ^ 2 * (1 - sin θ ^ 2)
      = (∑ j ∈ range n, μ ^ j * cos ((2 * j + 1) * θ)) ^ 2 := by
    rw [← cos_sq', ← mul_pow, sum_mul]; congr 1
    exact sum_congr rfl fun j _ => by rw [mul_assoc, (rotc_trig1 θ j).1]
  have e2 : (∑ j ∈ range n, μ ^ j * (rotc (sin θ ^ 2) (1, 1) j).2) ^ 2 * sin θ ^ 2
      = (∑ j ∈ range n, μ ^ j * sin ((2 * j + 1) * θ)) ^ 2 := by
    rw [← mul_pow, sum_mul]; congr 1
    exact sum_congr rfl fun j _ => by rw [mul_assoc, (rotc_trig1 θ j).2]
  rw [testp, e1, e2]
  set M := (∑ j ∈ range n, μ ^ j * cos ((2 * j + 1) * θ)) ^ 2
    + (∑ j ∈ range n, μ ^ j * sin ((2 * j + 1) * θ)) ^ 2
  set N := ∑ j ∈ range n, μ ^ j
  set σ := sin θ ^ 2
  set u := μ ^ n
  have s0 : 0 ≤ sin (n * θ) ^ 2 := sq_nonneg _
  have s1 : sin (n * θ) ^ 2 ≤ 1 := sin_sq_le_one _
  have N0 : 0 < N := by
    by_contra hc; push Not at hc; nlinarith
  have eN : N ^ 2 * (4 * μ * τ) = (1 - u) ^ 2 := by rw [← hμ, ← geo]; ring
  have eM : M * (τ + σ) * (4 * μ) = (1 - u) ^ 2 + 4 * u * sin (n * θ) ^ 2 := by rw [← c, hμ]; ring
  have ts : 0 < τ + σ := by positivity
  constructor
  · rw [div_le_div_iff₀ ts (by positivity)]
    have : τ * N ^ 2 * (4 * μ) ≤ M * (τ + σ) * (4 * μ) := by
      rw [eM]; nlinarith [mul_nonneg u0.le s0]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) ts]
    have : M * (τ + σ) * (4 * μ) ≤ 1.03 * τ * N ^ 2 * (4 * μ) := by
      have : 1.03 * τ * N ^ 2 * (4 * μ) = 1.03 * (1 - u) ^ 2 := by rw [← eN]; ring
      rw [eM, this]; nlinarith [mul_nonneg u0.le (sub_nonneg.2 s1)]
    exact le_of_mul_le_mul_right this (by positivity)

/-- The parameters of Test exist for every τ > 0. -/
theorem test_param {τ : ℝ} (hτ : 0 < τ) :
    ∃ (μ : ℝ) (n : ℕ), 0 < μ ∧ μ < 1 ∧ (1 - μ) ^ 2 = 4 * μ * τ ∧ μ ^ n ≤ exp (-5) := by
  have a := sq_sqrt hτ.le
  have b := sq_sqrt (show 0 ≤ 1 + τ by positivity)
  have a0 := sqrt_pos.2 hτ
  have b1 : 1 ≤ √(1 + τ) := one_le_sqrt.2 (by linarith)
  have lt : √τ < √(1 + τ) := sqrt_lt_sqrt hτ.le (by linarith)
  have m0 : 0 < (√(1 + τ) - √τ) ^ 2 := pow_pos (sub_pos.2 lt) 2
  have e : 1 - (√(1 + τ) - √τ) ^ 2 = 2 * √τ * (√(1 + τ) - √τ) := by nlinarith
  have m1 : (√(1 + τ) - √τ) ^ 2 < 1 := by nlinarith [mul_pos a0 (sub_pos.2 lt)]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (exp_pos (-5)) m1
  exact ⟨_, n, m0, m1, by rw [e, mul_pow, mul_pow, a]; ring, hn.le⟩

end QuantumRewinding
