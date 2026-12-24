import Cost.Proof.Short.Rest
/-! # A small move of the centre moves a Gaussian little -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Gauss Finset Real
open Cost.Ladder (tail)
open scoped ENNReal

theorem shift_near {a v v' : ℝ} (ha : 7 ≤ a) (ha' : a ≤ 11) (hv : |v| ≤ 1) (h : |v - v'| ≤ 1 / 2 ^ 219) :
    statDist (gauss a v) (gauss a v') ≤ 1 / 2 ^ 213 := by
  have a0 : 0 < a := by linarith
  set δ := |v - v'|
  have δ1 : δ ≤ 1 := h.trans (by norm_num)
  set ε := δ * 401 / (2 * a ^ 2)
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ 5 / 2 ^ 219 := by
    simp only [ε]; rw [div_le_iff₀ (by positivity)]
    have : (98 : ℝ) ≤ 2 * a ^ 2 := by nlinarith
    have : 0 ≤ δ := abs_nonneg _
    nlinarith
  have d := delta_lt_one (show (1 : ℝ) ≤ 7 by norm_num)
  have d0 := delta_nonneg 7
  have d7 : delta 7 ≤ delta 3 := delta_antitone (by norm_num) (by norm_num)
  have ds := delta_small
  have tm := theta_mem (show (0 : ℝ) < 7 by norm_num) ha
  set K := exp ε * ((1 + delta 7) / (1 - delta 7))
  have q : 0 < 1 - delta 7 := by linarith
  have K1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_exp ε0) (by rw [le_div_iff₀ q]; linarith)
  have Ksmall : K - 1 ≤ 1 / 2 ^ 214 := by
    have e1 : exp ε ≤ 1 + 2 * ε := by
      refine (exp_bound_div_one_sub_of_interval ε0 (by linarith [ε1, show (5 : ℝ) / 2 ^ 219 < 1 by norm_num])).trans ?_
      rw [div_le_iff₀ (by linarith [ε1, show (5 : ℝ) / 2 ^ 219 < 1 by norm_num])]
      nlinarith [ε1]
    have e2 : (1 + delta 7) / (1 - delta 7) ≤ 1 + 1 / 2 ^ 253 := by
      have : (1 + delta 7) / (1 - delta 7) ≤ (1 + delta 3) / (1 - delta 3) := by
        have q3 : 0 < 1 - delta 3 := by linarith [delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num)]
        rw [div_le_div_iff₀ q q3]; nlinarith
      linarith
    have : K ≤ (1 + 2 * ε) * (1 + 1 / 2 ^ 253) := by
      have := exp_pos ε
      exact mul_le_mul e1 e2 (by positivity) (by positivity)
    have : (1 + 2 * (5 / 2 ^ 219 : ℝ)) * (1 + 1 / 2 ^ 253) ≤ 1 + 1 / 2 ^ 214 := by norm_num
    nlinarith
  -- each place in the window
  have win : ∀ x : ℤ, |(x : ℝ) - v| ≤ 200 → gauss a v x ≤ .ofReal K * gauss a v' x := fun x hx => by
    rw [gauss_apply a0.ne', gauss_apply a0.ne', ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have t1 := (tm v).1; have t2 := (tm v').2
    have tp := theta_pos a0 v; have tp' := theta_pos a0 v'
    have b : ((x : ℝ) - v') ^ 2 - ((x : ℝ) - v) ^ 2 ≤ δ * 401 := by
      have e : ((x : ℝ) - v') ^ 2 - ((x : ℝ) - v) ^ 2 = (v - v') * (2 * ((x : ℝ) - v) + (v - v')) := by ring
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    have r : rho a (x - v) ≤ exp ε * rho a (x - v') := by
      rw [rho, rho, ← exp_add]
      refine exp_le_exp.2 ?_
      simp only [ε]
      have : (((x : ℝ) - v') ^ 2 - ((x : ℝ) - v) ^ 2) / (2 * a ^ 2) ≤ δ * 401 / (2 * a ^ 2) :=
        div_le_div_of_nonneg_right b (by positivity)
      have e : -((x : ℝ) - v) ^ 2 / (2 * a ^ 2) = -((x : ℝ) - v') ^ 2 / (2 * a ^ 2) +
          (((x : ℝ) - v') ^ 2 - ((x : ℝ) - v) ^ 2) / (2 * a ^ 2) := by ring
      linarith
    have th : 1 / theta a v ≤ (1 + delta 7) / (1 - delta 7) * (1 / theta a v') := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ tp (mul_pos q tp')]
      have S0 : 0 < a * √(2 * π) := by positivity
      nlinarith
    calc rho a (x - v) / theta a v = rho a (x - v) * (1 / theta a v) := by ring
      _ ≤ (exp ε * rho a (x - v')) * ((1 + delta 7) / (1 - delta 7) * (1 / theta a v')) :=
          mul_le_mul r th (one_div_pos.2 tp).le (mul_pos (exp_pos _) (rho_pos _ _)).le
      _ = _ := by simp only [K]; ring
  rw [statDist_eq_excess]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  have each : ∀ x : ℤ, gauss a v x - gauss a v' x ≤ (.ofReal K - 1) * gauss a v' x +
      {x : ℤ | 199 < x.natAbs}.indicator (gauss a v) x := fun x => by
    by_cases hx : |(x : ℝ) - v| ≤ 200
    · refine le_trans ?_ le_self_add
      rw [ENNReal.sub_mul (fun _ _ => (gauss a v').apply_ne_top x), one_mul]
      exact tsub_le_tsub_right (win x hx) _
    · have : 199 < x.natAbs := by
        have h1 : (199 : ℝ) < |(x : ℝ)| := by
          have h2 : |(x : ℝ) - v| ≤ |(x : ℝ)| + |v| := abs_sub _ _
          have h3 : 200 < |(x : ℝ) - v| := lt_of_not_ge hx
          linarith
        have : (199 : ℝ) < (x.natAbs : ℝ) := by rw [Nat.cast_natAbs]; exact_mod_cast h1
        exact_mod_cast this
      rw [Set.indicator_of_mem (show x ∈ {x : ℤ | 199 < x.natAbs} from this)]
      exact tsub_le_self.trans le_add_self
  calc excess (gauss a v) (gauss a v') ≤ ∑' x, ((.ofReal K - 1) * gauss a v' x + {x : ℤ | 199 < x.natAbs}.indicator (gauss a v) x) :=
        ENNReal.tsum_le_tsum each
    _ = (.ofReal K - 1) + (gauss a v).toOuterMeasure {x | 199 < x.natAbs} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, PMF.toOuterMeasure_apply]
    _ ≤ .ofReal (1 / 2 ^ 214) + .ofReal (2 / 2 ^ 233) := by
        refine add_le_add ?_ ?_
        · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]; exact ENNReal.ofReal_le_ofReal Ksmall
        · have := tail_gauss a0 hv (T := 199) (by push_cast; linarith)
          rw [Cost.Ladder.tail] at this
          exact (ENNReal.le_ofReal_iff_toReal_le (event_ne_top _ _) (by positivity)).2 this
    _ ≤ _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem shift_near' {a u u' : ℝ} (ha : 7 ≤ a) (ha' : a ≤ 11) (h : |u - u'| ≤ 1 / 2 ^ 219) :
    statDist (gauss a u) (gauss a u') ≤ 1 / 2 ^ 213 := by
  have a0 : a ≠ 0 := by linarith
  set t := ⌊u⌋
  have e1 : gauss a u = (gauss a (u - t)).map (· + t) := by rw [gauss_map_add a0, sub_add_cancel]
  have e2 : gauss a u' = (gauss a (u' - t)).map (· + t) := by rw [gauss_map_add a0, sub_add_cancel]
  rw [e1, e2]
  refine (statDist_map _ _ _).trans (shift_near ha ha' ?_ ?_)
  · have := Int.floor_le u; have := Int.lt_floor_add_one u
    rw [abs_le]; constructor <;> linarith
  · rwa [show u - t - (u' - t) = u - u' by ring]
end Cost.Short
