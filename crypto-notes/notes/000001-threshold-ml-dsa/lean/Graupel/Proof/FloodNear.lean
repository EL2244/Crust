import Graupel.Proof.FloodRules
open Common.Hop.Moment
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open Common.Hop (moment)
open scoped ENNReal
variable {β γ : Type} {P Q R : PMF β} {a t T th u v : ℝ}

theorem slope_low {b : ℝ} (hb : 1 ≤ b) (t0 : 0 ≤ t) : 1 + b * (t - 1) ≤ t ^ b := by
  simpa using one_add_mul_self_le_rpow_one_add (s := t - 1) (by linarith) hb
theorem slope_high {b : ℝ} (hb : 1 ≤ b) (t1 : 1 ≤ t) : t ^ b - 1 ≤ b * t ^ (b - 1) * (t - 1) := by
  have t0 : 0 < t := by linarith
  have h := slope_low (t := t⁻¹) hb (by positivity)
  have e : t ^ b = t * t ^ (b - 1) := by rw [rpow_sub_one t0.ne']; field_simp
  have p := rpow_pos_of_pos t0 b
  rw [inv_rpow t0.le] at h
  have := mul_le_mul_of_nonneg_left h p.le
  rw [mul_inv_cancel₀ p.ne', e] at this
  have e' : t * t ^ (b - 1) * (1 + b * (t⁻¹ - 1)) = t * t ^ (b - 1) - b * t ^ (b - 1) * (t - 1) := by field_simp; ring
  linarith
theorem second_order (ha : 2 ≤ a) (T1 : 1 ≤ T) (t0 : 0 ≤ t) (tT : t ≤ T) :
    t ^ a ≤ 1 + a * (t - 1) + a * (a - 1) * T ^ (a - 2) / 2 * (t - 1) ^ 2 := by
  set K := T ^ (a - 2) with hK
  have K1 : 1 ≤ K := one_le_rpow T1 (by linarith)
  let f : ℝ → ℝ := fun x => 1 + a * (x - 1) + a * (a - 1) * K / 2 * (x - 1) ^ 2 - x ^ a
  have d (x : ℝ) : HasDerivAt f (a * ((a - 1) * K * (x - 1) - (x ^ (a - 1) - 1))) x := by
    have h1 := ((hasDerivAt_id x).sub_const 1)
    have := (((h1.const_mul a).const_add 1).add ((h1.pow 2).const_mul (a * (a - 1) * K / 2))).sub
      (hasDerivAt_rpow_const (x := x) (p := a) (.inr (by linarith)))
    exact this.congr_deriv (by simp; ring)
  have c : Continuous f := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
  have z : f 1 = 0 := by simp [f]
  suffices 0 ≤ f t by simp only [f] at this; linarith
  rcases le_total t 1 with h | h
  · refine z ▸ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) c.continuousOn
      (fun x _ => (d x).hasDerivWithinAt) (fun x hx => ?_) ⟨t0, h⟩ ⟨zero_le_one, le_rfl⟩ h
    rw [interior_Icc] at hx
    have := slope_low (t := x) (b := a - 1) (by linarith) hx.1.le
    have : (a - 1) * K * (x - 1) ≤ (a - 1) * (x - 1) := by
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ a - 1 by linarith) (sub_nonneg.2 K1)) (sub_nonneg.2 hx.2.le)]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · refine z ▸ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 T) c.continuousOn
      (fun x _ => (d x).hasDerivWithinAt) (fun x hx => ?_) ⟨le_rfl, T1⟩ ⟨h, tT⟩ h
    rw [interior_Icc] at hx
    have := slope_high (t := x) (b := a - 1) (by linarith) hx.1.le
    have k : x ^ (a - 1 - 1) ≤ K := by
      rw [show a - 1 - 1 = a - 2 by ring]; exact rpow_le_rpow (by linarith [hx.1]) hx.2.le (by linarith)
    have : (a - 1) * x ^ (a - 1 - 1) * (x - 1) ≤ (a - 1) * K * (x - 1) := by
      have := hx.1.le; have : 0 ≤ a - 1 := by linarith
      gcongr
    exact mul_nonneg (by linarith) (by linarith)
theorem Within.nonneg (h : Within th P Q) : 0 ≤ th := by
  have := ENNReal.tsum_le_tsum fun b => (h b).2
  rw [ENNReal.tsum_mul_left, P.tsum_coe, Q.tsum_coe, mul_one, ENNReal.one_le_ofReal] at this
  linarith
theorem Within.div (ha : 2 ≤ a) (h : Within th P Q) : Div a P Q (ratio a th) := by
  have t0 := h.nonneg
  set c := a * (a - 1) * (1 + th) ^ (a - 2) / 2 * th ^ 2 with hc
  have c0 : 0 ≤ c := by have : 0 ≤ a - 1 := by linarith
                        positivity
  have term (b : β) : P b ^ a * Q b ^ (1 - a) * (1 : β → ℝ≥0∞) b + .ofReal a * Q b ≤ .ofReal a * P b + .ofReal (1 + c) * Q b := by
    by_cases z : Q b = 0
    · have : P b = 0 := by simpa [z] using (h b).2
      simp [z, this, show 0 < a by linarith]
    obtain ⟨l, u⟩ := h b
    lift P b to NNReal using P.apply_ne_top b with p
    lift Q b to NNReal using Q.apply_ne_top b with q
    have q0 : (0 : ℝ) < q := by simpa [pos_iff_ne_zero] using z
    have p0 : (0 : ℝ) ≤ p := p.2
    rw [← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_coe_nnreal (p := q)] at l u ⊢
    rw [← ENNReal.ofReal_mul' q0.le, ENNReal.ofReal_le_ofReal_iff p0] at l
    rw [← ENNReal.ofReal_mul' q0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at u
    rw [Pi.one_apply, mul_one, ENNReal.ofReal_rpow_of_nonneg p0 (by linarith), ENNReal.ofReal_rpow_of_pos q0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' q0.le, ← ENNReal.ofReal_mul' q0.le,
      ← ENNReal.ofReal_mul' p0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have s := second_order (t := p / q) (T := 1 + th) ha (by linarith) (by positivity) ((div_le_iff₀ q0).2 u)
    have e : (p : ℝ) ^ a * (q : ℝ) ^ (1 - a) = (p / q) ^ a * q := by
      rw [div_rpow p0 q0.le, rpow_sub q0, rpow_one]; field_simp
    have sq : ((p : ℝ) / q - 1) ^ 2 ≤ th ^ 2 := sq_le_sq' (by linarith [(le_div_iff₀ q0).2 l]) (by linarith [(div_le_iff₀ q0).2 u])
    have k : a * (a - 1) * (1 + th) ^ (a - 2) / 2 * ((p : ℝ) / q - 1) ^ 2 ≤ c := by
      have : 0 ≤ a - 1 := by linarith
      rw [hc]; gcongr
    have := mul_le_mul_of_nonneg_right (s.trans (add_le_add_right k _)) q0.le
    have e2 : (1 + a * (p / q - 1) + c) * q = a * p + (1 + c) * q - a * q := by field_simp; ring
    rw [e]; linarith
  have S := ENNReal.tsum_le_tsum term
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, P.tsum_coe, Q.tsum_coe, mul_one] at S
  rw [add_comm (ENNReal.ofReal a), ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at S
  refine le_trans S (ENNReal.ofReal_le_ofReal (le_trans (by linarith [add_one_le_exp c]) (exp_le_exp.2 ?_)))
  have : (1 + th) ^ (a - 2) ≤ (1 + th) ^ a := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc c ≤ a * (a - 1) * (1 + th) ^ a / 2 * th ^ 2 := by
        have : 0 ≤ a - 1 := by linarith
        rw [hc]; gcongr
    _ = _ := by rw [ratio]; ring
theorem ratio_mono (ha : 0 ≤ a) (u0 : 0 ≤ u) (l : u ≤ v) : ratio a u ≤ ratio a v := by
  unfold ratio; gcongr

theorem Within.trans (h : Within u P Q) (h' : Within v Q R) (u1 : u ≤ 1) : Within (u + v + u * v) P R := fun b => by
  have := h.nonneg
  have := h'.nonneg
  constructor
  · refine le_trans ?_ ((mul_le_mul_right (h' b).1 _).trans (h b).1)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]; gcongr; nlinarith
  · refine (h b).2.trans ((mul_le_mul_right (h' b).2 _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]; congr 2; ring
theorem Within.bind (h : Within u P Q) (K : β → PMF γ) : Within u (P.bind K) (Q.bind K) := fun c => by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
  exact ⟨ENNReal.tsum_le_tsum fun b => mul_le_mul_left (h b).1 _, ENNReal.tsum_le_tsum fun b => mul_le_mul_left (h b).2 _⟩
def Band (u : ℝ) (P Q : PMF β) : Prop := ∀ b, ex (-u) * Q b ≤ P b ∧ P b ≤ ex u * Q b
theorem Band.mono (h : Band u P Q) (l : u ≤ v) : Band v P Q := fun b =>
  ⟨le_trans (mul_le_mul_left (ex_mono (by linarith)) _) (h b).1, (h b).2.trans (mul_le_mul_left (ex_mono l) _)⟩
theorem Band.trans (h : Band u P Q) (h' : Band v Q R) : Band (u + v) P R := fun b => by
  rw [neg_add, ex_add, ex_add, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_right (h' b).1 _).trans (h b).1, (h b).2.trans (mul_le_mul_right (h' b).2 _)⟩
theorem Band.symm (h : Band u P Q) : Band u Q P := fun b => by
  have e : ex (-u) * ex u = 1 := by rw [← ex_add, neg_add_cancel, ex_zero]
  exact ⟨(mul_le_mul_right (h b).2 _).trans_eq (by rw [← mul_assoc, e, one_mul]),
    le_trans (by rw [← mul_assoc, mul_comm (ex u), e, one_mul]) (mul_le_mul_right (h b).1 _)⟩
theorem Band.bind (h : Band u P Q) (K : β → PMF γ) : Band u (P.bind K) (Q.bind K) := fun c => by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
  exact ⟨ENNReal.tsum_le_tsum fun b => mul_le_mul_left (h b).1 _, ENNReal.tsum_le_tsum fun b => mul_le_mul_left (h b).2 _⟩
theorem Band.within (h : Band u P Q) (u0 : 0 ≤ u) (u1 : u ≤ 1) (l : u * (1 + u) ≤ th) : Within th P Q := fun b =>
  ⟨le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith [add_one_le_exp (-u)])) _) (h b).1,
    (h b).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      have := abs_le.1 (abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg u0]; exact u1))
      nlinarith [this.2])) _)⟩
end Graupel.Proof.Flood
