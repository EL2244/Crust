import QuantumRewinding.ClockFilters
/-! Amplification, truncation and the read with the clock, for abstract operators. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section scalar
open Real
theorem sin_ratio {u a : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (a0 : 0 < a) (a1 : a ≤ π / 2) :
    sin (u * a) ≤ sin (u * (π / 2)) * sin a := by
  have pp := pi_pos
  have lin : ∀ x : ℝ, HasDerivAt (fun x => u * x) u x := fun x => by simpa using (hasDerivAt_id x).const_mul u
  have dk : ∀ x, HasDerivAt (fun x => u * cos (u * x) * sin x - sin (u * x) * cos x)
      ((1 - u ^ 2) * (sin (u * x) * sin x)) x := fun x => by
    have := (((lin x).cos.const_mul u).mul (hasDerivAt_sin x)).sub ((lin x).sin.mul (hasDerivAt_cos x))
    exact this.congr_deriv (by ring)
  have mk := monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2)) (fun x _ => (dk x).continuousAt.continuousWithinAt)
    (fun x _ => (dk x).differentiableAt.differentiableWithinAt) fun x hx => by
      have hx := interior_subset hx
      rw [(dk x).deriv]
      exact mul_nonneg (by nlinarith) (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg u0 hx.1)
        (by nlinarith [hx.1, hx.2])) (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])))
  have sp : ∀ x ∈ Set.Icc a (π / 2), 0 < sin x := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have dh : ∀ x ∈ Set.Icc a (π / 2), HasDerivAt (fun x => sin (u * x) / sin x)
      ((u * cos (u * x) * sin x - sin (u * x) * cos x) / sin x ^ 2) x := fun x hx => by
    have := (lin x).sin.div (hasDerivAt_sin x) (sp x hx).ne'
    exact this.congr_deriv (by ring)
  have mh := monotoneOn_of_deriv_nonneg (convex_Icc a (π / 2)) (fun x hx => (dh x hx).continuousAt.continuousWithinAt)
    (fun x hx => (dh x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => by
      have hx := interior_subset hx
      rw [(dh x hx).deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      simpa using mk ⟨le_rfl, by linarith⟩ ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1])
  have := mh ⟨le_rfl, a1⟩ ⟨a1, le_rfl⟩ a1
  simp only [sin_pi_div_two, div_one] at this
  rwa [div_le_iff₀ (sp a ⟨le_rfl, a1⟩)] at this
/-- σ₀ = sin²(π/2C') for C' = 2m + 1. -/
def sig0 (m : ℕ) : ℝ := sin (π / (2 * (2 * m + 1))) ^ 2
theorem ang0 (m : ℕ) : 0 < π / (2 * (2 * m + 1)) ∧ π / (2 * (2 * m + 1)) ≤ π / 2 :=
  ⟨by positivity, div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
theorem sig0_pos (m : ℕ) : 0 < sig0 m :=
  pow_pos (sin_pos_of_pos_of_lt_pi (ang0 m).1 (by linarith [(ang0 m).2, pi_pos])) 2
theorem amp_scalar (m : ℕ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ sig0 m) : σ ≤ sig0 m * (σ * (rotc σ (1, 1) m).2 ^ 2) := by
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 (h1.trans (sin_sq_le_one _))
  obtain ⟨a0, a1⟩ := ang0 m
  have pp := pi_pos
  have s0 := sin_nonneg_of_nonneg_of_le_pi t0 (by linarith)
  have l : θ ≤ π / (2 * (2 * m + 1)) := by
    by_contra c
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) t1 (not_le.1 c)
    exact absurd h1 (not_le.2 (pow_lt_pow_left₀ this (sin_nonneg_of_nonneg_of_le_pi a0.le (by linarith)) two_ne_zero))
  have r := sin_ratio (div_nonneg t0 a0.le) ((div_le_one a0).2 l) a0 a1
  rw [div_mul_cancel₀ _ a0.ne', show θ / (π / (2 * (2 * m + 1))) * (π / 2) = (2 * m + 1) * θ by field_simp,
    ← (rotc_trig1 θ m).2] at r
  refine (pow_le_pow_left₀ s0 r 2).trans (le_of_eq ?_)
  rw [sig0]; ring
theorem trunc_scalar {μ τ σ : ℝ} {n : ℕ} (hτ : 0 < τ) (m0 : 0 < μ) (m1 : μ < 1) (e : (1 - μ) ^ 2 = 4 * μ * τ)
    (hn : μ ^ n < 1) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ * ((∑ j ∈ range n, μ ^ j)⁻¹ * ∑ j ∈ range n, μ ^ j * (rotc σ (1, 1) j).2 - (1 + μ) / (1 - μ) * (τ / (τ + σ))) ^ 2
      ≤ (2 * μ ^ n / (1 - μ ^ n)) ^ 2 := by
  obtain ⟨θ, -, -, rfl⟩ := exists_angle h0 h1
  have p := sin_sq_add_cos_sq θ
  have key : ∀ m : ℕ, (∑ j ∈ range m, μ ^ j * sin ((2 * j + 1) * θ)) * ((1 - μ) ^ 2 + 4 * μ * sin θ ^ 2)
      = (1 + μ) * sin θ - μ ^ m * ((1 + μ) * sin θ * cos (2 * m * θ) + (1 - μ) * cos θ * sin (2 * m * θ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      set y := (2 * (m : ℝ) + 1) * θ with hy
      have e1 : 2 * (m : ℝ) * θ = y - θ := by rw [hy]; ring
      have e2 : 2 * ((m + 1 : ℕ) : ℝ) * θ = y + θ := by rw [hy]; push_cast; ring
      rw [e1, cos_sub, sin_sub] at ih
      rw [sum_range_succ, e2, cos_add, sin_add, ← hy, pow_succ μ]
      linear_combination ih - μ ^ m * sin y * (1 - μ) ^ 2 * p
  have k := key n
  have D0 : 0 < τ + sin θ ^ 2 := by positivity
  have a : 0 < 1 - μ := by linarith
  have b : 0 < 1 - μ ^ n := by linarith
  have s : sin θ * ∑ j ∈ range n, μ ^ j * (rotc (sin θ ^ 2) (1, 1) j).2 = ∑ j ∈ range n, μ ^ j * sin ((2 * j + 1) * θ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← (rotc_trig1 θ j).2]; ring
  have g : ∑ j ∈ range n, μ ^ j = (1 - μ ^ n) / (1 - μ) := by rw [eq_div_iff a.ne', geom_sum_mul_neg]
  have p2 := sin_sq_add_cos_sq (2 * n * θ)
  set D := (1 - μ) ^ 2 + 4 * μ * sin θ ^ 2 with hD
  have Dp : 0 < D := by positivity
  set w := (1 + μ) * sin θ * cos (2 * n * θ) + (1 - μ) * cos θ * sin (2 * n * θ) with hw
  have D2 : D = ((1 - μ) * cos θ) ^ 2 + ((1 + μ) * sin θ) ^ 2 := by rw [hD]; linear_combination -(1 - μ) ^ 2 * p
  have w1 : w ^ 2 ≤ D := by
    have : D = w ^ 2 + ((1 + μ) * sin θ * sin (2 * n * θ) - (1 - μ) * cos θ * cos (2 * n * θ)) ^ 2 := by
      rw [D2, hw]; linear_combination -(((1 - μ) * cos θ) ^ 2 + ((1 + μ) * sin θ) ^ 2) * p2
    rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)
  have w2 : ((1 + μ) * sin θ - w) ^ 2 ≤ 4 * D := by
    nlinarith [sq_nonneg ((1 - μ) * cos θ), sq_nonneg ((1 + μ) * sin θ + w)]
  have w3 : (1 - μ) ^ 2 ≤ D := le_add_of_nonneg_right (by positivity)
  have t : τ / (τ + sin θ ^ 2) = (1 - μ) ^ 2 / D := by rw [hD, e]; field_simp
  rw [← mul_pow, mul_sub, mul_left_comm, s, eq_div_of_mul_eq Dp.ne' k, g, t,
    show ((1 - μ ^ n) / (1 - μ))⁻¹ * (((1 + μ) * sin θ - μ ^ n * w) / D) - sin θ * ((1 + μ) / (1 - μ) * ((1 - μ) ^ 2 / D))
      = 2 * μ ^ n / (1 - μ ^ n) * ((1 - μ) * ((1 + μ) * sin θ - w) / (2 * D)) by field_simp; ring, mul_pow]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [div_pow, div_le_one (by positivity), mul_pow]
  exact (mul_le_mul w3 w2 (sq_nonneg _) Dp.le).trans (le_of_eq (by ring))
end scalar

section two
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : PIso ι) (hY : Proj Y)
include hι hY
theorem Y_rot {σ : ℝ} {v : E} (hv : (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v) (j : ℕ) :
    Y ((Rot ι Y ^ j) (ι v)) = ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := by
  have r : (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v) + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := by
    rw [← rot_pow hι hY hv (1, 1) j]; simp
  rw [r]; simp [hY.ap]
omit hι in
theorem Y_fn {K : E →ₗ[ℂ] F} (g : ℝ → ℝ) (h : ∀ (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → K v = (g σ : ℂ) • Y (ι v))
    (χ : E) : ‖K χ‖ ^ 2 = ∑ i, el (X_pos (ι := ι) hY).sym i * g (el (X_pos (ι := ι) hY).sym i) ^ 2
      * co (X_pos (ι := ι) hY).sym χ i := by
  set hX := (X_pos (ι := ι) hY).sym
  obtain ⟨G, hG⟩ := exists_fn hX fun σ => (g σ : ℂ)
  have e : K = Y ∘ₗ ι ∘ₗ G := ext_eig hX fun σ v hv => by simp only [comp_apply, hG σ v hv, map_smul, h σ v hv]
  have h4 := IsFn.ev hX (g := fun σ => σ) isFn_self (G χ)
  rw [ev_conj, hY.ev_eq] at h4
  rw [e, comp_apply, comp_apply, h4]
  exact Finset.sum_congr rfl fun i _ => by rw [hG.co hX, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
/-- m rotations multiply the success by at least 1/σ₀ if X ≼ σ₀. -/
theorem amplify (m : ℕ) (h : ∀ x, ‖Y (ι x)‖ ^ 2 ≤ sig0 m * ‖x‖ ^ 2) (χ : E) :
    ‖Y (ι χ)‖ ^ 2 ≤ sig0 m * ‖Y ((Rot ι Y ^ m) (ι χ))‖ ^ 2 := by
  have a := Y_fn hY (K := Y ∘ₗ (Rot ι Y ^ m) ∘ₗ ι) _ (fun σ v hv => Y_rot hι hY hv m) χ
  have b := IsFn.ev (X_pos (ι := ι) hY).sym (g := fun σ => σ) isFn_self χ
  rw [ev_conj, hY.ev_eq] at b
  rw [comp_apply, comp_apply] at a
  rw [a, b, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (amp_scalar m (el_mem hι hY i).1 ?_) (co_nonneg _ _ _)
  rw [el_eq, ev_conj, hY.ev_eq]
  exact (h _).trans_eq (by rw [eb_norm, mul_one])
theorem trunc {μ τ : ℝ} {n : ℕ} (hτ : 0 < τ) (m0 : 0 < μ) (m1 : μ < 1) (e : (1 - μ) ^ 2 = 4 * μ * τ) (hn : μ ^ n < 1)
    (ψ : E) : ‖Y (testK (Rot ι Y) μ n (ι ψ)) - (((1 + μ) / (1 - μ) : ℝ) : ℂ) • Y (ι (ridge τ (ι† ∘ₗ Y ∘ₗ ι) ψ))‖ ^ 2
      ≤ (2 * μ ^ n / (1 - μ ^ n)) ^ 2 * ‖ψ‖ ^ 2 := by
  have a := Y_fn hY (K := Y ∘ₗ testK (Rot ι Y) μ n ∘ₗ ι - (((1 + μ) / (1 - μ) : ℝ) : ℂ) • (Y ∘ₗ ι ∘ₗ ridge τ (ι† ∘ₗ Y ∘ₗ ι)))
    (fun σ => (∑ j ∈ range n, μ ^ j)⁻¹ * ∑ j ∈ range n, μ ^ j * (rotc σ (1, 1) j).2 - (1 + μ) / (1 - μ) * (τ / (τ + σ)))
    (fun σ v hv => by
      simp only [testK, comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
        Y_rot hι hY hv, ridge_fn (X_pos (ι := ι) hY) hτ σ v hv, smul_smul, ← Finset.sum_smul, ← sub_smul]
      push_cast; rfl) ψ
  refine a.trans_le ?_
  rw [← sum_co (X_pos (ι := ι) hY).sym, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (trunc_scalar hτ m0 m1 e hn (el_mem hι hY i).1 (el_mem hι hY i).2) (co_nonneg _ _ _)
end two

/-- The circuit of Test before its last measurement: Σ_j a_j R^j ⊗ |j⟩ with a_j² proportional to μ^j. -/
def tc (R : F →ₗ[ℂ] F) (μ : ℝ) (n : ℕ) : F →ₗ[ℂ] Reg (Fin n) F :=
  col fun j => ((√(μ ^ (j : ℕ) / ∑ i ∈ range n, μ ^ i) : ℝ) : ℂ) • R ^ (j : ℕ)
section tc
variable {μ : ℝ} {n : ℕ} (m0 : 0 < μ) (hn : 0 < n)
include m0 hn
theorem geo_pos : 0 < ∑ i ∈ range n, μ ^ i := Finset.sum_pos (fun _ _ => by positivity) ⟨0, mem_range.2 hn⟩
theorem tc_norm {R : F →ₗ[ℂ] F} (u : Uni R) (y : F) : ‖tc R μ n y‖ ^ 2 = ‖y‖ ^ 2 := by
  have p := geo_pos m0 hn
  simp only [tc, col_norm, LinearMap.smul_apply, nsmul, (u.pow _).norm,
    fun j : ℕ => Real.sq_sqrt (div_pos (pow_pos m0 j) p).le, ← Finset.sum_mul, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun j => μ ^ j), div_self p.ne', one_mul]
theorem tc_acc (R : F →ₗ[ℂ] F) (y : F) : (tc (1 : F →ₗ[ℂ] F) μ n)† (tc R μ n y) = testK R μ n y := by
  have p := geo_pos m0 hn
  rw [tc, adj_col, row_ap, testK, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum,
    ← Fin.sum_univ_eq_sum_range fun j => (((∑ i ∈ range n, μ ^ i)⁻¹ : ℝ) : ℂ) • (((μ ^ j : ℝ) : ℂ) • R ^ j) y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, sym_adj (sym_rsmul sym_one _)]
  simp only [tc, col_ap, LinearMap.smul_apply, Module.End.one_apply, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_pos (pow_pos m0 j) p).le]
  rw [div_eq_inv_mul]
theorem tc_iso : (tc (1 : F →ₗ[ℂ] F) μ n)† ∘ₗ tc 1 μ n = 1 := gram_eq Proj.one (tc_norm m0 hn Uni.one)
end tc
theorem tc_inter {R D : F →ₗ[ℂ] F} (c : D * R = R * D) (μ : ℝ) (n : ℕ) : amp D ∘ₗ tc R μ n = tc R μ n ∘ₗ D := by
  ext1 y; ext1 j
  exact LinearMap.congr_fun (Commute.smul_right (Commute.pow_right c j) _) y

/-- The parameters of the read: C' = 2m + 1, k' = k, truncation n. -/
structure ReadPar (τβ τ η μ : ℝ) (n m k : ℕ) : Prop where
  τβ0 : 0 < τβ
  τ0 : 0 < τ
  τη : τ ≤ η
  η8 : η ≤ 1 / 8
  μ0 : 0 < μ
  μ1 : μ < 1
  eq : (1 - μ) ^ 2 = 4 * μ * τ
  odd : Real.log (1 / (τβ * η)) ≤ 1 / sig0 m
  hk : k = ⌈(1 + 3 * η) / (sig0 m * η)⌉₊
  cut : μ ^ n ≤ η / (7 * √(k * η))
namespace ReadPar
variable {τβ τ η μ : ℝ} {n m k : ℕ} (p : ReadPar τβ τ η μ n m k)
include p
theorem η0 : 0 < η := p.τ0.trans_le p.τη
theorem kb : 1 + 3 * η ≤ k * (sig0 m * η) ∧ k * (sig0 m * η) ≤ 1 + 4 * η := by
  have s := mul_pos (sig0_pos m) p.η0
  have η0 := p.η0
  have a := Nat.le_ceil ((1 + 3 * η) / (sig0 m * η))
  have b := (Nat.ceil_lt_add_one (show 0 ≤ (1 + 3 * η) / (sig0 m * η) by positivity)).le
  rw [← p.hk] at a b
  rw [← sub_le_iff_le_add, le_div_iff₀ s] at b
  exact ⟨(div_le_iff₀ s).1 a, by nlinarith [mul_le_of_le_one_left η0.le (show sig0 m ≤ 1 from Real.sin_sq_le_one _)]⟩
theorem k1 : 1 ≤ k * η := by
  have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p.η0.le (show sig0 m ≤ 1 from Real.sin_sq_le_one _))
    (Nat.cast_nonneg (α := ℝ) k)
  linarith [p.kb.1, p.η0]
theorem small : μ ^ n ≤ 1 / 56 ∧ k * η * (2 * μ ^ n / (1 - μ ^ n)) ^ 2 ≤ 0.09 * η ^ 2 := by
  have r1 : 1 ≤ √(k * η) := Real.one_le_sqrt.2 p.k1
  have c := p.cut
  have v0 := (pow_pos p.μ0 n).le
  rw [le_div_iff₀ (by linarith)] at c
  have a : μ ^ n ≤ 1 / 56 := by nlinarith [p.η8]
  refine ⟨a, ?_⟩
  rw [← Real.sq_sqrt (zero_le_one.trans p.k1), ← mul_pow, show 0.09 * η ^ 2 = (0.3 * η) ^ 2 by ring]
  refine pow_le_pow_left₀ (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))) ?_ 2
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith [p.η0]
theorem n0 : 0 < n := Nat.pos_of_ne_zero fun e => by have := p.small.1; rw [e] at this; norm_num at this
theorem k0 : 0 < k := Nat.pos_of_ne_zero fun e => by have := p.k1; rw [e] at this; norm_num at this
theorem far : 1 ≤ (1 + η) ^ k * (τβ * η) := by
  have η0 := p.η0
  have t := mul_pos p.τβ0 η0
  have s := sig0_pos m
  rw [← div_le_iff₀ t, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
  refine p.odd.trans ?_
  have l := Real.le_log_one_add_of_nonneg η0.le
  rw [div_le_iff₀ (by linarith)] at l
  have l0 : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
  have := mul_le_mul_of_nonneg_right p.kb.1 l0
  rw [div_le_iff₀ s]
  refine le_of_mul_le_mul_right ?_ η0
  nlinarith
end ReadPar

/-- The steps of the read before the rotations.  X g has the form X₀ + gK with κ = ⟨K⟩; (ι i, Y) realises X(g_(i+1)) and Y' ≼ Y is the mark. -/
theorem steps {τβ τ η μ g : ℝ} {n m k : ℕ} (p : ReadPar τβ τ η μ n m k) (hg : 0 < g) {X : ℝ → E →ₗ[ℂ] E}
    {a κ : E → ℝ} (hX : ∀ g, Pos (X g)) (lin : ∀ g, 0 ≤ g → ∀ x, ev (X g) x = a x + g * κ x) {ι : ℕ → E →ₗ[ℂ] F}
    {Y Y' : F →ₗ[ℂ] F} (hι : ∀ i, PIso (ι i)) (hY : Proj Y) (hY' : Proj Y') (le : Y' * Y = Y')
    (re : ∀ i, (ι i)† ∘ₗ Y ∘ₗ ι i = X (g / (1 + η) ^ (i + 1)))
    (mk : ∀ i x, ‖Y' (ι i x)‖ ^ 2 = g / (1 + η) ^ (i + 1) * κ x) (ψ : E) :
    η * ∑ i ∈ range k, ‖Y' (testK (Rot (ι i) Y) μ n (ι i ψ))‖ ^ 2 ≤ (1 + 3 * η) * ‖ψ‖ ^ 2 ∧
    ev (ridge τ (X (g / (1 + η) ^ k))) ψ - ev (ridge τ (X g)) ψ - η * ‖ψ‖ ^ 2
      ≤ η * ∑ i ∈ range k, ‖Y' (testK (Rot (ι i) Y) μ n (ι i ψ))‖ ^ 2 := by
  have η0 := p.η0
  have τ0 := p.τ0
  set G : ℕ → ℝ := fun i => g / (1 + η) ^ i with hG
  have G0 : ∀ i, 0 ≤ G i := fun i => by positivity
  have Gs : ∀ i, G i = (1 + η) * G (i + 1) := fun i => by simp only [hG, pow_succ]; field_simp
  set υ : ℕ → ℝ := fun i => ev (ridge τ (X (G i))) ψ with hυ
  set Υ : ℕ → ℝ := fun i => G i * κ (ridge τ (X (G i)) ψ) / τ with hΥ
  have tan : ∀ i j, υ i - (G j - G i) * κ (ridge τ (X (G i)) ψ) / τ ≤ υ j := fun i j => by
    refine le_of_eq_of_le ?_ (ridge_dual (hX _) τ0 ψ (ridge τ (X (G i)) ψ))
    simp only [hυ]
    rw [ridge_dual_eq (hX (G i)) τ0, lin _ (G0 i), lin _ (G0 j)]; ring
  have s1 : υ k - υ 0 ≤ η * ∑ i ∈ range k, Υ (i + 1) := by
    rw [← Finset.sum_range_sub, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := tan (i + 1) i
    rw [Gs i] at this
    refine le_of_le_of_eq (sub_le_comm.1 this) ?_
    simp only [hΥ]; ring
  have s2 : η * ∑ i ∈ range k, Υ (i + 1) ≤ (1 + η) * ‖ψ‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show υ (k + 1) - υ 1 ≤ ‖ψ‖ ^ 2 from
      (sub_le_self _ ((ridge_pos (hX _) τ0).nonneg ψ)).trans (ridge_le_one (hX _) τ0 ψ)) (by linarith))
    rw [← Finset.sum_range_sub fun i => υ (i + 1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (tan (i + 1) (i + 1 + 1)) _) (by linarith))
    simp only [hΥ]
    generalize κ (ridge τ (X (G (i + 1))) ψ) = c
    rw [Gs (i + 1)]; ring
  have sm := p.small
  set δ := (2 * μ ^ n / (1 - μ ^ n)) ^ 2 * ‖ψ‖ ^ 2 with hδ
  have one : ∀ i, 0 ≤ Υ (i + 1) ∧ η * ‖Y' (testK (Rot (ι i) Y) μ n (ι i ψ))‖ ^ 2
      ≤ (1 + 0.3 * η) * (1 + τ) * (η * Υ (i + 1)) + (η + 1 / 0.3) * δ ∧
      (1 - 0.3 * η) * (1 + τ) * (η * Υ (i + 1)) - 1 / 0.3 * δ ≤ η * ‖Y' (testK (Rot (ι i) Y) μ n (ι i ψ))‖ ^ 2 := fun i => by
    have t := (hY'.le _).trans (trunc (hι i) hY τ0 p.μ0 p.μ1 p.eq (n := n) (by linarith [sm.1]) ψ)
    rw [map_sub, map_smul, ← Module.End.mul_apply Y' Y, ← Module.End.mul_apply Y' Y, le, re, ← hδ] at t
    have nu : ‖(((1 + μ) / (1 - μ) : ℝ) : ℂ) • Y' (ι i (ridge τ (X (G (i + 1))) ψ))‖ ^ 2 = (1 + τ) * Υ (i + 1) := by
      have μ0 := p.μ0
      rw [nsmul, mk, div_pow, show (1 + μ) ^ 2 = 4 * μ * (1 + τ) by linear_combination p.eq, p.eq]
      simp only [hΥ, hG]; field_simp
    have Υ0 : 0 ≤ Υ (i + 1) := nonneg_of_mul_nonneg_right (nu ▸ sq_nonneg _) (by linarith)
    change ‖_ - (((1 + μ) / (1 - μ) : ℝ) : ℂ) • Y' (ι i (ridge τ (X (G (i + 1))) ψ))‖ ^ 2 ≤ δ at t
    generalize (((1 + μ) / (1 - μ) : ℝ) : ℂ) • Y' (ι i (ridge τ (X (G (i + 1))) ψ)) = u at *
    obtain ⟨d, hd⟩ : ∃ d, Y' (testK (Rot (ι i) Y) μ n (ι i ψ)) = d + u := ⟨_, (sub_add_cancel _ u).symm⟩
    rw [hd, add_sub_cancel_right] at t
    have a1 := mul_le_mul_of_nonneg_left (two_re d u (show 0 < 0.3 * η by positivity)) η0.le
    have a2 := mul_le_mul_of_nonneg_left (two_re d (-u) (show 0 < 0.3 * η by positivity)) η0.le
    rw [inner_neg_right, Complex.neg_re, norm_neg] at a2
    rw [mul_add, show η * (‖d‖ ^ 2 / (0.3 * η)) = 1 / 0.3 * ‖d‖ ^ 2 by field_simp, nu] at a1 a2
    rw [hd, nadd, nu]
    have a3 := mul_le_mul_of_nonneg_left t η0.le
    have a4 := mul_nonneg η0.le (sq_nonneg ‖d‖)
    refine ⟨Υ0, by linarith, by linarith⟩
  have b1 := Finset.sum_le_sum fun i (_ : i ∈ range k) => (one i).2.1
  have b2 := Finset.sum_le_sum fun i (_ : i ∈ range k) => (one i).2.2
  have b0 := mul_nonneg η0.le (Finset.sum_nonneg fun i (_ : i ∈ range k) => (one i).1)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_range,
    nsmul_eq_mul] at b1 b2
  have w0 := sq_nonneg ‖ψ‖
  have c1 : k * δ ≤ 0.09 * η * ‖ψ‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ η0
    have := mul_le_mul_of_nonneg_right sm.2 w0
    rw [hδ]; linarith
  have e0 : υ 0 = ev (ridge τ (X g)) ψ := by simp [hυ, hG]
  change _ ∧ υ k - _ - _ ≤ _
  rw [← e0]
  generalize η * ∑ i ∈ range k, Υ (i + 1) = A at *
  generalize ‖ψ‖ ^ 2 = s at *
  have c2 : (1 + τ) * A ≤ (1 + η) * ((1 + η) * s) := mul_le_mul (by linarith [p.τη]) s2 b0 (by linarith)
  have c3 := mul_le_mul_of_nonneg_left c2 η0.le
  have c4 := mul_le_mul_of_nonneg_left c1 η0.le
  have c5 := mul_nonneg τ0.le b0
  have d1 := mul_nonneg η0.le w0
  have d2 := mul_le_mul_of_nonneg_right p.η8 d1
  have d3 := mul_le_mul_of_nonneg_right p.η8 (mul_nonneg η0.le d1)
  constructor <;> linarith

end QuantumRewinding
