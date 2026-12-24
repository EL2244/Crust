import Sylvanite.Proof.Math.Sample.Defs
/-! The convolution ladder: integer combinations of Gaussians are Gaussian up to smoothing error. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

/-- A law whose weights are those of `q` times a factor in [lo, hi] is dominated by hi / lo. -/
theorem dom_of_factor {α : Type} {p q : PMF α} {g : α → ℝ≥0∞} {C lo hi : ℝ≥0∞}
    (hp : ∀ a, p a = q a * g a * C) (hlo : ∀ a, lo ≤ g a) (hhi : ∀ a, g a ≤ hi)
    (h0 : lo ≠ 0) (hT : lo ≠ ∞) : Dom (hi / lo) 0 p q := by
  have h1 : lo * C ≤ 1 := by
    calc lo * C = ∑' a, q a * lo * C := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]
      _ ≤ ∑' a, p a := ENNReal.tsum_le_tsum fun a => by rw [hp]; gcongr; exact hlo a
      _ = 1 := p.tsum_coe
  have h2 : C ≤ lo⁻¹ := by
    rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hT), mul_comm]; exact h1
  refine Dom.of_apply fun a => ?_
  calc p a = q a * g a * C := hp a
    _ ≤ q a * hi * lo⁻¹ := by gcongr; exact hhi a
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Sends (v, t) to the point (y, x) at position t on the line z1 y + z2 x = v. -/
def lineEquiv {z1 z2 a b : ℤ} (h : a * z1 + b * z2 = 1) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (a * p.1 + z2 * p.2, b * p.1 - z1 * p.2)
  invFun p := (z1 * p.1 + z2 * p.2, b * p.1 - a * p.2)
  left_inv p := by
    ext
    · show z1 * (a * p.1 + z2 * p.2) + z2 * (b * p.1 - z1 * p.2) = p.1
      linear_combination p.1 * h
    · show b * (a * p.1 + z2 * p.2) - a * (b * p.1 - z1 * p.2) = p.2
      linear_combination p.2 * h
  right_inv p := by
    ext
    · show a * (z1 * p.1 + z2 * p.2) + z2 * (b * p.1 - a * p.2) = p.1
      linear_combination p.1 * h
    · show b * (z1 * p.1 + z2 * p.2) - z1 * (b * p.1 - a * p.2) = p.2
      linear_combination p.2 * h

/-- One convolution step. -/
theorem conv_dom {S s η : ℝ} {z1 z2 : ℤ} (hS : 0 < S) (hs : 0 < s) (hz : IsCoprime z1 z2)
    (hη : 0 < η) (hsm : η ^ 2 * ((z2 : ℝ) ^ 2 / S ^ 2 + (z1 : ℝ) ^ 2 / s ^ 2) ≤ 1)
    (he : eps1 η < 1) :
    Dom (ENNReal.ofReal ((1 + eps1 η) / (1 - eps1 η))) 0
      ((dGauss S 0).bind fun y => (dGauss s 0).map fun x => z1 * y + z2 * x)
      (dGauss √((z1 : ℝ) ^ 2 * S ^ 2 + (z2 : ℝ) ^ 2 * s ^ 2) 0) := by
  classical
  obtain ⟨a, b, hab⟩ := hz
  have hne : (z1 : ℝ) ≠ 0 ∨ (z2 : ℝ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : z1 = 0 := by exact_mod_cast hc.1
    have h2 : z2 = 0 := by exact_mod_cast hc.2
    simp [h1, h2] at hab
  set A : ℝ := (z2 : ℝ) ^ 2 / S ^ 2 + (z1 : ℝ) ^ 2 / s ^ 2 with hA
  set V : ℝ := (z1 : ℝ) ^ 2 * S ^ 2 + (z2 : ℝ) ^ 2 * s ^ 2 with hV
  have hA0 : 0 < A := by rcases hne with h | h <;> positivity
  have hV0 : 0 < V := by rcases hne with h | h <;> positivity
  have hVA : V = A * S ^ 2 * s ^ 2 := by rw [hA, hV]; field_simp; ring
  set σ : ℝ := √A⁻¹ with hσ
  have hσ2 : σ ^ 2 = A⁻¹ := Real.sq_sqrt (by positivity)
  have hσ0 : 0 < σ := by positivity
  have hησ : η ≤ σ := by
    apply Real.le_sqrt_of_sq_le
    rw [← one_div, le_div_iff₀ hA0]; exact hsm
  set c : ℤ → ℝ := fun v => (b * v * z1 / s ^ 2 - a * v * z2 / S ^ 2) / A with hc
  have hab' : (a : ℝ) * z1 + b * z2 = 1 := by exact_mod_cast hab
  have key : ∀ v t : ℤ, (((a * v + z2 * t : ℤ) : ℝ) - 0) ^ 2 / S ^ 2 +
      (((b * v - z1 * t : ℤ) : ℝ) - 0) ^ 2 / s ^ 2 =
      ((v : ℝ) - 0) ^ 2 / √V ^ 2 + (t - c v) ^ 2 / σ ^ 2 := by
    intro v t
    rw [Real.sq_sqrt hV0.le, hσ2, hVA]
    push_cast
    set y : ℝ := a * v + z2 * t with hy
    set x : ℝ := b * v - z1 * t with hx
    have h1 : (v : ℝ) = z1 * y + z2 * x := by rw [hy, hx]; linear_combination (-(v : ℝ)) * hab'
    have h2 : t - c v = (z2 * y / S ^ 2 - z1 * x / s ^ 2) / A := by
      rw [eq_div_iff hA0.ne', hc, sub_mul, div_mul_cancel₀ _ hA0.ne', hA, hy, hx]; ring
    have h3 : (y ^ 2 / S ^ 2 + x ^ 2 / s ^ 2) * A =
        (z1 * y + z2 * x) ^ 2 / (S ^ 2 * s ^ 2) + (z2 * y / S ^ 2 - z1 * x / s ^ 2) ^ 2 := by
      rw [hA]; field_simp; ring
    rw [h2, sub_zero, sub_zero, sub_zero, eq_div_of_mul_eq hA0.ne' h3, ← h1]
    field_simp
  set Z : ℝ → ℝ≥0∞ := fun w => ∑' n : ℤ, rho ((n - 0) ^ 2 / w ^ 2) with hZ
  have hb := fun v => tsum_rho_one_dim hη hησ (c v)
  have he0 := eps1_nonneg η
  have hlo : 0 < σ * (1 - eps1 η) := mul_pos hσ0 (by linarith)
  have := dom_of_factor (p := (dGauss S 0).bind fun y => (dGauss s 0).map fun x => z1 * y + z2 * x)
    (q := dGauss √V 0) (g := fun v => ∑' t : ℤ, rho ((t - c v) ^ 2 / σ ^ 2))
    (C := Z √V * (Z S)⁻¹ * (Z s)⁻¹) ?_ (fun v => (hb v).1) (fun v => (hb v).2)
    (by simpa using hlo) ENNReal.ofReal_ne_top
  · rwa [← ENNReal.ofReal_div_of_pos hlo, mul_div_mul_left _ _ hσ0.ne'] at this
  intro v
  have hZV : (Z √V)⁻¹ * Z √V = 1 :=
    ENNReal.inv_mul_cancel (tsum_rho_ne_zero _) (tsum_rho_ne_top (Real.sqrt_pos.2 hV0) 0)
  rw [PMF.bind_apply]
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod, ← (lineEquiv hab).tsum_eq, ENNReal.tsum_prod', tsum_eq_single v]
  · rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun t => ?_
    have hv : v = z1 * (a * v + z2 * t) + z2 * (b * v - z1 * t) := by linear_combination (-v) * hab
    rw [if_pos (by exact hv)]
    simp only [lineEquiv, Equiv.coe_fn_mk]
    rw [dGauss_apply hS, dGauss_apply hs, dGauss_apply (Real.sqrt_pos.2 hV0)]
    have hk := congrArg rho (key v t)
    rw [rho_add, rho_add] at hk
    calc _ = (rho ((((a * v + z2 * t : ℤ) : ℝ) - 0) ^ 2 / S ^ 2) *
          rho ((((b * v - z1 * t : ℤ) : ℝ) - 0) ^ 2 / s ^ 2)) * 1 * ((Z S)⁻¹ * (Z s)⁻¹) := by ring
      _ = _ := by rw [hk, ← hZV]; ring
  · intro v' hv'
    rw [ENNReal.tsum_eq_zero]
    intro t
    rw [if_neg, mul_zero]
    simp only [lineEquiv, Equiv.coe_fn_mk]
    intro h; apply hv'; linear_combination -h - v' * hab

/-- Smoothing error at squared width 2143.08 / 82. -/
theorem eps_step : eps1 √(2143.08 / 82) ≤ 25 / 64 / 2 ^ 116 := by
  have hη : (0 : ℝ) < √(2143.08 / 82) := by positivity
  have h2 : √(2143.08 / 82 : ℝ) ^ 2 = 2143.08 / 82 := Real.sq_sqrt (by norm_num)
  have hx : Real.exp (-Real.pi * √(2143.08 / 82) ^ 2) ≤ 0.77 / 2 ^ 118 := by
    have hl := Real.log_two_lt_d9
    have hp := Real.pi_gt_d6
    have e1 : Real.exp (-(118 * Real.log 2)) = 1 / 2 ^ 118 := by
      rw [Real.exp_neg, show (118 : ℝ) = (118 : ℕ) by norm_num, Real.exp_nat_mul,
        Real.exp_log two_pos, one_div]
    have e2 : Real.exp (-0.31) ≤ 0.77 := by
      have := Real.add_one_le_exp (0.31 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      exact le_trans (by norm_num) this
    calc _ ≤ Real.exp (-0.31 + -(118 * Real.log 2)) := by
          rw [h2]; apply Real.exp_le_exp.2; nlinarith
      _ ≤ 0.77 * (1 / 2 ^ 118) := by rw [Real.exp_add, e1]; gcongr
      _ = _ := by ring
  refine (eps1_le hη).trans ?_
  set x := Real.exp (-Real.pi * √(2143.08 / 82) ^ 2)
  have hx0 : 0 < x := Real.exp_pos _
  have hx3 : x ^ 3 ≤ (1 / 10) ^ 3 := by gcongr; exact hx.trans (by norm_num)
  rw [div_le_iff₀ (by nlinarith)]
  calc 2 * x ≤ 2 * (0.77 / 2 ^ 118) := by gcongr
    _ ≤ 25 / 64 / 2 ^ 116 * (1 - (1 / 10) ^ 3) := by norm_num
    _ ≤ _ := by gcongr

/-- One admissible ladder step from squared width `W s0²`. -/
theorem step_dom (hs0 : 2143.08 < s0 ^ 2) {W z1 z2 : ℤ} (hW : 0 < W) (hz : Int.gcd z1 z2 = 1)
    (hg : z1 ^ 2 * W + z2 ^ 2 ≤ 82 * W) :
    Dom (1 + 13 / 16 / 2 ^ 116) 0
      ((dGauss (s0 * √(W : ℝ)) 0).bind fun y => (dGauss s0 0).map fun x => z1 * y + z2 * x)
      (dGauss (s0 * √((z1 ^ 2 * W + z2 ^ 2 : ℤ) : ℝ)) 0) := by
  have h0 : 0 < s0 := by
    have : 0 ≤ s0 := Real.sqrt_nonneg _
    rcases this.lt_or_eq with h | h
    · exact h
    · rw [← h] at hs0; norm_num at hs0
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hg' : (z1 : ℝ) ^ 2 * W + z2 ^ 2 ≤ 82 * W := by exact_mod_cast hg
  have hsq : (s0 * √(W : ℝ)) ^ 2 = s0 ^ 2 * W := by rw [mul_pow, Real.sq_sqrt hW'.le]
  have he := eps_step
  have he0 := eps1_nonneg √(2143.08 / 82)
  have he1 : eps1 √(2143.08 / 82) ≤ 1 / 100 := he.trans (by norm_num)
  have := conv_dom (S := s0 * √(W : ℝ)) (s := s0) (η := √(2143.08 / 82)) (by positivity) h0
    (Int.isCoprime_iff_gcd_eq_one.2 hz) (by positivity) ?_ (by linarith)
  · rw [hsq, show (z1 : ℝ) ^ 2 * (s0 ^ 2 * W) + z2 ^ 2 * s0 ^ 2 = s0 ^ 2 * (z1 ^ 2 * W + z2 ^ 2) by
      ring, Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le] at this
    push_cast
    refine this.mono ?_ le_rfl
    have : (1 + 13 / 16 / 2 ^ 116 : ℝ≥0∞) = ENNReal.ofReal (1 + 13 / 16 / 2 ^ 116) := by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by linarith)]
    set δ : ℝ := 1 / 2 ^ 116 with hδ
    have hδ0 : 0 < δ := by positivity
    have a1 : (25 / 64 / 2 ^ 116 : ℝ) = 25 / 64 * δ := by rw [hδ]; ring
    have a2 : (13 / 16 / 2 ^ 116 : ℝ) = 13 / 16 * δ := by rw [hδ]; ring
    rw [a1] at he; rw [a2]
    nlinarith
  · rw [Real.sq_sqrt (by norm_num), hsq]
    have : (z2 : ℝ) ^ 2 / (s0 ^ 2 * W) + z1 ^ 2 / s0 ^ 2 = (z1 ^ 2 * W + z2 ^ 2) / (s0 ^ 2 * W) := by
      field_simp; ring
    rw [this, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith

/-- The steps of a ladder, from a start value of squared width `W s0²`. -/
theorem steps_dom (hs0 : 2143.08 < s0 ^ 2) (l : Ladder) : ∀ {W : ℤ} {c : ℝ≥0∞} {p : PMF ℤ},
    0 < W → l.okFrom W = true → Dom c 0 p (dGauss (s0 * √(W : ℝ)) 0) →
    Dom (c * (1 + 13 / 16 / 2 ^ 116) ^ l.length) 0
      (p.bind fun y => (iid (dGauss s0 0) l.length).map fun xs =>
        (l.zip xs).foldl (fun y s => s.1.1 * y + s.1.2 * s.2) y)
      (dGauss (s0 * √((l.foldl (fun W z => z.1 ^ 2 * W + z.2 ^ 2) W : ℤ) : ℝ)) 0) := by
  induction l with
  | nil => intro W c p _ _ h; simpa [PMF.pure_map] using h
  | cons z l ih =>
    intro W c p hW hok h
    simp only [Ladder.okFrom, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, hz⟩, hg⟩, hok⟩ := hok
    have hs := (h.bind (f := fun y => (dGauss s0 0).map fun x => z.1 * y + z.2 * x)
      fun _ => Dom.refl _).trans (step_dom hs0 hW hz hg)
    have := ih (W := z.1 ^ 2 * W + z.2 ^ 2) (by positivity) hok (by simpa using hs)
    simpa [iid_succ, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def,
      pow_succ', mul_assoc] using this

/-- A ladder fed with ideal base samples. -/
theorem climb_dom (hs0 : 2143.08 < s0 ^ 2) {l : Ladder} (hl : l.okFrom 1 = true) :
    Dom ((1 + 13 / 16 / 2 ^ 116) ^ l.length) 0
      ((iid (dGauss s0 0) (l.length + 1)).map (climb l)) (dGauss (width l) 0) := by
  have := steps_dom hs0 l (W := 1) (c := 1) (p := dGauss s0 0) one_pos hl
    (by simpa using Dom.refl _)
  simpa [iid_succ, PMF.map_bind, PMF.map_comp, Function.comp_def, climb, width, Ladder.W] using this

end Sylvanite.Sample
