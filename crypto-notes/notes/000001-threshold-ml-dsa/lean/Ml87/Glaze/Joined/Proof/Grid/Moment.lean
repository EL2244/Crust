import Ml87.Glaze.Joined.Proof.Grid.Ratio
/-! # The divergence of one coefficient -/
noncomputable section
namespace Glaze.Game.Grid.Narrow
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (rho_sqrt tsum_rho join)
open Finset (univ range)
open scoped ENNReal
variable {ι : Type} [Fintype ι] {p : ℝ} {V : ι → ℝ} {v g : ℝ}

theorem fall_one_le (h : Facts p V v g) : fall v 1 ≤ 1 / 40 := by
  have : fall v 1 ≤ exp (-3.9) := exp_le_exp.2 (by nlinarith [pi_sq_gt, h.post.1])
  have e := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3.9 by norm_num) 9
  rw [exp_neg] at this
  exact this.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) e))
/-- The mean of a quadratic exponent under the piece given the estimates. -/
theorem mean_tilt (h : Facts p V v g) {D ε β B κ G d₀ : ℝ} (one : 2 * fall v 1 ≤ D) (two : 3 * fall v 2 ≤ ε) (hd : d₀ ≤ 1 - D - ε) (d0 : 0 < d₀) (hβ : |β| ≤ B) (κ0 : 0 ≤ κ)
    (κ1 : 2 * κ * v < 1) (hG : 0 ≤ G) (wide : 1 ≤ G ^ 2 * (1 - 2 * κ * v)) (c : ℝ) : let u := v / (1 - 2 * κ * v)
    mean (gauss √v c) (fun s => .ofReal (exp (β * (s - c) + κ * (s - c) ^ 2))) ≤
      .ofReal (exp (B ^ 2 * u / 2 + (D * (19.74 * (u - v) + 6.2832 * B * u) + 2 * ε) / d₀) * G) := by
  intro u
  have hv : 0 < v := by linarith [h.post.1]
  have w : 0 < 1 - 2 * κ * v := by linarith
  have vu : v ≤ u := le_div_self hv.le w (by nlinarith)
  have hu : 0 < u := hv.trans_le vu
  have s := sqrt_pos.2 hv; have s' := sqrt_pos.2 hu
  have B0 := (abs_nonneg _).trans hβ
  have lo := (abs_le.1 ((theta_near hv 1 (by push_cast; nlinarith [pi_sq_gt, h.post.1]) c).trans (show _ ≤ ε by norm_num; exact two))).1
  have f2 : fall u 2 ≤ fall v 2 := exp_le_exp.2 (neg_le_neg (by gcongr))
  have f1 : fall u 1 ≤ fall v 1 := exp_le_exp.2 (neg_le_neg (by gcongr))
  have hi := (abs_le.1 ((theta_near hu 1 (by push_cast; nlinarith [pi_sq_gt, h.post.1]) (c + β * u)).trans (show _ ≤ ε by norm_num; linarith))).2
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_mul] at lo hi
  have root : √u ≤ G * √v := sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt hv.le, div_le_iff₀ w]; nlinarith⟩
  have hκ : κ = 1 / (2 * v) - 1 / (2 * u) := by rw [show 1 / (2 * u) = (1 - 2 * κ * v) / (2 * v) by simp only [u]; rw [mul_div_assoc', one_div_div]]; field_simp; ring
  clear_value u
  have F0 := fall_pos v 1; have F0' := fall_pos u 1
  have gap : fall v 1 - fall u 1 ≤ fall v 1 * (19.74 * (u - v)) := by
    have e : fall u 1 = fall v 1 * exp (-(2 * π ^ 2 * (u - v))) := by rw [fall, fall, ← exp_add]; congr 1; ring
    have := add_one_le_exp (-(2 * π ^ 2 * (u - v)))
    have q : π ^ 2 ≤ 9.87 := by nlinarith [pi_lt_d4, pi_pos]
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right q (sub_nonneg.2 vu), mul_le_mul_of_nonneg_left this F0.le]
  have turn : cos (2 * π * (c + β * u)) - cos (2 * π * c) ≤ 6.2832 * B * u := by
    refine (le_abs_self _).trans ((abs_cos_sub_cos_le _ _).trans ?_)
    rw [show 2 * π * (c + β * u) - 2 * π * c = 2 * π * u * β by ring, abs_mul, abs_of_pos (by positivity)]
    nlinarith [mul_le_mul (show 2 * π * u ≤ 6.2832 * u by nlinarith [pi_lt_d4]) hβ (abs_nonneg _) (by positivity)]
  have cb := abs_le.1 (abs_cos_le_one (2 * π * c)); have cb' := abs_le.1 (abs_cos_le_one (2 * π * (c + β * u)))
  have ε0 : 0 ≤ ε := le_trans (by have := fall_pos v 2; positivity) two
  set d := 1 + 2 * fall v 1 * cos (2 * π * c) - ε with hd'
  have dd : d₀ ≤ d := by nlinarith
  set S := D * (19.74 * (u - v) + 6.2832 * B * u) + 2 * ε with hS
  have uv := sub_nonneg.2 vu
  have D0 : 0 ≤ D := by linarith
  have num : 1 + 2 * fall u 1 * cos (2 * π * (c + β * u)) + ε ≤ d + S := by
    have a := mul_le_mul_of_nonneg_left turn (show 0 ≤ 2 * fall v 1 by positivity)
    have b := mul_le_mul_of_nonneg_right one (show 0 ≤ 19.74 * (u - v) + 6.2832 * B * u by positivity)
    have e := mul_nonneg (sub_nonneg.2 f1) (show 0 ≤ 1 + cos (2 * π * (c + β * u)) by linarith)
    rw [hd', hS]; linarith
  have S0 : 0 ≤ S := by positivity
  have n0 : 0 < √(2 * π) := by positivity
  have dp := d0.trans_le dd
  rw [mean_exp_eq s.ne' s'.ne' c (c + β * u) (β ^ 2 * u / 2) _ fun x => by
    rw [sq_sqrt hv.le, sq_sqrt hu.le, hκ]; field_simp; ring]
  refine ENNReal.ofReal_le_ofReal ?_
  have top : theta √u (c + β * u) ≤ G * √v * √(2 * π) * (d + S) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at hi
    have t := mul_le_mul (show ε + (1 + 2 * fall u 1 * cos (2 * π * (c + β * u))) ≤ d + S by linarith) (mul_le_mul_of_nonneg_right root n0.le) (by positivity) (by positivity)
    exact hi.trans (t.trans_eq (mul_comm ..))
  have bot : √v * √(2 * π) * d ≤ theta √v c := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at lo
    exact le_trans (le_of_eq (by rw [hd']; ring)) lo
  have ratio : (d + S) / d ≤ exp (S / d₀) := by
    rw [add_div, div_self dp.ne', add_comm]
    exact (add_le_add_left (div_le_div_of_nonneg_left S0 d0 dd) _).trans (add_one_le_exp _)
  calc _ ≤ exp (B ^ 2 * u / 2) * (G * √v * √(2 * π) * (d + S)) / (√v * √(2 * π) * d) := by
        refine div_le_div₀ (by positivity) (mul_le_mul (exp_le_exp.2 ?_) top (theta_pos s' _).le (exp_pos _).le) (by positivity) bot
        have := sq_le_sq' (abs_le.1 hβ).1 (abs_le.1 hβ).2
        gcongr
    _ = exp (B ^ 2 * u / 2) * ((d + S) / d) * G := by field_simp
    _ ≤ _ := by rw [exp_add]; gcongr
/-- The mean of the part of the exponent that reads the centre alone. -/
theorem mean_centre (h : Facts p V v g) {a A D ε d₀ s₁ s₂ : ℝ} (one : 2 * fall v 1 ≤ D) (ε0 : 0 ≤ ε) (hd : d₀ ≤ 1 - D - ε) (d0 : 0 < d₀) (ha : |a| ≤ A) (A1 : A / d₀ ≤ 1)
    (h₁ : spin p V v 1 ≤ s₁) (h₂ : spin p V v 2 ≤ s₂) : let X := A / d₀
    mean (seen p V) (fun y => .ofReal (exp (-a * cos (2 * π * centre V v y) / (1 + 2 * fall v 1 * cos (2 * π * centre V v y) - ε)))) ≤
      .ofReal (1 + A * s₁ + X * ε + (X * D + (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * X ^ 2) * ((1 + s₂) / 2)) := by
  intro X
  have A0 := (abs_nonneg _).trans ha
  have X0 : 0 ≤ X := by positivity
  have F0 := fall_pos v 1
  have D0 : 0 ≤ D := by linarith
  set w := X * D + (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * X ^ 2 with hw
  have w0 : 0 ≤ w := by positivity
  obtain ⟨u, hu, cu⟩ : ∃ u : ℝ, (∀ c, -a * cos (2 * π * c) = |a| * cos (2 * π * (1 * c + u))) ∧ cos (2 * π * u) ≤ 1 := by
    rcases le_total 0 a with q | q
    · exact ⟨1 / 2, fun c => by rw [abs_of_nonneg q, show 2 * π * (1 * c + 1 / 2) = 2 * π * c + π by ring, cos_add_pi]; ring, cos_le_one _⟩
    · exact ⟨0, fun c => by rw [abs_of_nonpos q, one_mul, add_zero], cos_le_one _⟩
  have point (c : ℝ) : exp (-a * cos (2 * π * c) / (1 + 2 * fall v 1 * cos (2 * π * c) - ε)) + |a| ≤
      |a| * (1 + cos (2 * π * (1 * c + u))) + w / 2 * (1 + cos (2 * π * (2 * c + 0))) + (1 + X * ε) := by
    rw [mul_add |a|, ← hu, show 2 * π * (2 * c + 0) = 2 * (2 * π * c) by ring, cos_two_mul]
    have cb := abs_cos_le_one (2 * π * c)
    generalize cos (2 * π * c) = k at cb ⊢
    have cb' := abs_le.1 cb
    have dd : d₀ ≤ 1 + 2 * fall v 1 * k - ε := by nlinarith
    have dp := d0.trans_le dd
    have size : |-a * k / (1 + 2 * fall v 1 * k - ε)| ≤ X * |k| := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos dp, div_mul_eq_mul_div]; gcongr
    have shift : -a * k / (1 + 2 * fall v 1 * k - ε) ≤ -a * k + X * (D * k ^ 2 + ε) := by
      have e : -a * k / (1 + 2 * fall v 1 * k - ε) = -a * k + a * (2 * fall v 1 * k ^ 2 - ε * k) / (1 + 2 * fall v 1 * k - ε) := by
        rw [div_eq_iff dp.ne', add_mul, div_mul_cancel₀ _ dp.ne']; ring
      have b : |2 * fall v 1 * k ^ 2 - ε * k| ≤ D * k ^ 2 + ε := abs_le.2 ⟨by nlinarith [sq_nonneg k, mul_nonneg ε0 (sub_nonneg.2 cb'.2)],
        by nlinarith [sq_nonneg k, mul_nonneg ε0 (show 0 ≤ 1 + k by linarith), mul_le_mul_of_nonneg_right one (sq_nonneg k)]⟩
      rw [e, div_mul_eq_mul_div]
      refine add_le_add_right ((le_abs_self _).trans ?_) _
      rw [abs_div, abs_mul, abs_of_pos dp]; gcongr
    generalize -a * k / _ = x at size shift ⊢
    have x1 : |x| ≤ X := size.trans (mul_le_of_le_one_right X0 cb)
    have t := (abs_le.1 (exp_bound (x1.trans A1) (n := 4) four_pos)).2
    rw [Even.pow_abs (by decide)] at t
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    have x2 : x ^ 2 ≤ X ^ 2 * k ^ 2 := by rw [← mul_pow, ← sq_abs, ← sq_abs (X * k), abs_mul, abs_of_nonneg X0]; gcongr
    have x3 : x ^ 2 ≤ X ^ 2 := sq_le_sq' (abs_le.1 x1).1 (abs_le.1 x1).2
    have q : x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) ≤ (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 x1).2 (sq_nonneg x), mul_le_mul_of_nonneg_left x3 (sq_nonneg x)]
    have r := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 1 / 2 + X / 6 + 5 * X ^ 2 / 96 by positivity)
    rw [hw]; nlinarith
  have wave (x : ℝ) : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  have a0 := abs_nonneg a
  have all := mean_mono (seen p V) (g := fun y => .ofReal (exp (-a * cos (2 * π * centre V v y) / (1 + 2 * fall v 1 * cos (2 * π * centre V v y) - ε))) + .ofReal |a|)
    (g' := fun y => .ofReal |a| * .ofReal (1 + cos (2 * π * (1 * centre V v y + u))) + .ofReal (w / 2) * .ofReal (1 + cos (2 * π * (2 * centre V v y + 0))) + .ofReal (1 + X * ε))
    fun y _ => by
      rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (exp_pos _).le a0,
        ← ENNReal.ofReal_add (mul_nonneg a0 (wave _)) (mul_nonneg (by positivity) (wave _)),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg a0 (wave _)) (mul_nonneg (by positivity) (wave _))) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (point _)
  have p₁ := spin_nonneg (p := p) (V := V) (v := v) 1; have p₂ := spin_nonneg (p := p) (V := V) (v := v) 2
  have n₁ : 0 ≤ 1 + spin p V v 1 * cos (2 * π * u) := by nlinarith [neg_one_le_cos (2 * π * u), spin_le_one h 1]
  rw [mean_add_const, mean_add_const, mean_add, mean_mul, mean_mul, seen_wave h, seen_wave h, mul_zero, cos_zero, mul_one, ← ENNReal.ofReal_mul a0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at all
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (all.trans ?_)
  have s₁0 := p₁.trans h₁; have s₂0 := p₂.trans h₂
  rw [← ENNReal.ofReal_add (by positivity) a0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul ha ((mul_le_of_le_one_right p₁ cu).trans h₁)
  nlinarith [mul_le_mul ha h₁ p₁ A0, mul_le_mul_of_nonneg_left (mul_le_of_le_one_right p₁ cu) a0, mul_le_mul_of_nonneg_left h₂ w0]
/-- The divergence of order `b + 1`. -/
theorem renyi_one (h : Facts p V v g) {b η ε D D₁ A d₀ s₁ s₂ G : ℝ} (b0 : 0 < b) (hε : ∑ k ∈ range 128, height p V v g (k + 1) ≤ 1 / 20)
    (hη : ∑ k ∈ range 127, height p V v g (k + 2) ≤ η) (η1 : η ≤ 1 / 20) (two : 3 * fall v 2 ≤ ε) (ε1 : ε ≤ 1 / 100) (one : 2 * fall v 1 ≤ D) (first : damped p V v g ≤ D₁)
    (apart : |2 * fall v 1 - damped p V v g| ≤ A) (hd : d₀ ≤ 1 - D - ε) (d0 : 0 < d₀) (A1 : b * A / d₀ ≤ 1) (h₁ : spin p V v 1 ≤ s₁) (h₂ : spin p V v 2 ≤ s₂) (hG : 0 ≤ G) :
    let φ := 6.2832 * (g / v); let B := b * D₁ * φ / d₀; let κ := b * D₁ * (3 * φ ^ 2) / d₀; let u := v / (1 - 2 * κ * v); let X := b * A / d₀
    2 * κ * v < 1 → 1 ≤ G ^ 2 * (1 - 2 * κ * v) →
    renyi (b + 1) (joint p V) (mapped p V v g) ≤ .ofReal (exp (b * ((η + ε + 1 / 10 ^ 7) / d₀ + 1 / 10 ^ 7) + (B ^ 2 * u / 2 + (D * (19.74 * (u - v) + 6.2832 * B * u) + 2 * ε) / d₀)) * G *
      (1 + b * A * s₁ + X * ε + (X * D + (1 / 2 + X / 6 + 5 * X ^ 2 / 96) * X ^ 2) * ((1 + s₂) / 2))) := by
  intro φ B κ u X κ1 wide
  have hv : 0 < v := by linarith [h.post.1]
  have hg : 0 < g := by linarith [h.gap.1]
  have k0 : 0 ≤ damped p V v g := mul_nonneg (height_nonneg _) (fall_pos ..).le
  have D₁0 := k0.trans first
  have η0 : 0 ≤ η := (Finset.sum_nonneg fun k _ => height_nonneg _).trans hη
  have ε0 : 0 ≤ ε := le_trans (by have := fall_pos v 2; positivity) two
  have F0 := fall_pos v 1
  have pos (c : ℝ) (s : ℤ) : 0 < ratio p V v g c s := (exp_pos _).trans_le (ratio_ge h hε hη η1 two ε1 c s)
  have e₁ : renyi (b + 1) (joint p V) (mapped p V v g) = mean (joint p V) fun x => .ofReal (ratio p V v g (centre V v x.1) x.2 ^ (1 - (b + 1) : ℝ)) := by
    rw [renyi_eq_sum]
    refine tsum_congr fun ⟨y, s⟩ => ?_
    rw [mapped_eq h hε, ENNReal.mul_rpow_of_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ← mul_assoc,
      split_rpow (PMF.apply_ne_top _ _) (by linarith), ENNReal.ofReal_rpow_of_pos (pos ..)]
  have e₃ : joint p V = (seen p V).bind fun y => (gauss √v (centre V v y)).map (y, ·) :=
    PMF.ext fun ⟨y, s⟩ => (posterior h y s).trans (pair_apply (seen p V) (fun y => gauss √v (centre V v y)) y s).symm
  let d (c : ℝ) := 1 + 2 * fall v 1 * cos (2 * π * c) - ε
  have dd (c) : d₀ ≤ d c := by have := neg_one_le_cos (2 * π * c); simp only [d]; nlinarith
  let β (c : ℝ) := -(b * damped p V v g * (2 * π * (g / v)) * sin (2 * π * c) / d c)
  have φ0 : 2 * π * (g / v) ≤ φ := by simp only [φ]; gcongr; linarith [pi_lt_d4]
  have hβ (c) : |β c| ≤ B := by
    have dp := d0.trans_le (dd c)
    simp only [β, B]
    rw [abs_neg, abs_div, abs_mul, abs_of_pos dp, abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) ((mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (by gcongr)) d0 (dd c)
  have point (c : ℝ) (s : ℤ) : ratio p V v g c s ^ (1 - (b + 1) : ℝ) ≤ exp (b * ((η + ε + 1 / 10 ^ 7) / d₀ + 1 / 10 ^ 7)) *
      (exp (-(b * (2 * fall v 1 - damped p V v g)) * cos (2 * π * c) / d c) * exp (β c * (s - c) + κ * (s - c) ^ 2)) := by
    have dp := d0.trans_le (dd c)
    refine (rpow_le_rpow_of_nonpos (exp_pos _) (ratio_ge h hε hη η1 two ε1 c s) (by linarith)).trans ?_
    rw [← exp_mul, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have a₁ : b * (damped p V v g * (3 * (2 * π * (g / v) * (s - c)) ^ 2) / d c) ≤ κ * (s - c) ^ 2 := by
      rw [mul_pow, show b * (damped p V v g * (3 * ((2 * π * (g / v)) ^ 2 * (s - c) ^ 2)) / d c) =
        b * damped p V v g * (3 * (2 * π * (g / v)) ^ 2) / d c * (s - c) ^ 2 by ring]
      simp only [κ]; gcongr; exact dd c
    have a₂ : b * ((η + ε + 1 / 10 ^ 7) / d c) ≤ b * ((η + ε + 1 / 10 ^ 7) / d₀) := by gcongr; exact dd c
    simp only [β]
    refine le_trans (le_of_eq ?_) (show b * ((η + ε + 1 / 10 ^ 7) / d c) + b * (1 / 10 ^ 7) + (-(b * (2 * fall v 1 - damped p V v g)) * cos (2 * π * c) / d c +
      (-(b * damped p V v g * (2 * π * (g / v)) * sin (2 * π * c) / d c) * (s - c) + b * (damped p V v g * (3 * (2 * π * (g / v) * (s - c)) ^ 2) / d c))) ≤ _ by linarith)
    simp only [d]; ring
  have κ0 : 0 ≤ κ := by simp only [κ]; positivity
  have inner (c) := mean_tilt h one two hd d0 (hβ c) κ0 κ1 hG wide c
  have outer := mean_centre h (a := b * (2 * fall v 1 - damped p V v g)) (A := b * A) one ε0 hd d0 (by rw [abs_mul, abs_of_pos b0]; gcongr) A1 h₁ h₂
  rw [e₁, e₃, mean_bind]
  simp only [mean_map]
  calc _ ≤ mean (seen p V) fun y => .ofReal (exp (b * ((η + ε + 1 / 10 ^ 7) / d₀ + 1 / 10 ^ 7))) *
        (.ofReal (exp (-(b * (2 * fall v 1 - damped p V v g)) * cos (2 * π * centre V v y) / d (centre V v y))) *
          .ofReal (exp (B ^ 2 * u / 2 + (D * (19.74 * (u - v) + 6.2832 * B * u) + 2 * ε) / d₀) * G)) := mean_mono _ fun y _ => by
        refine (mean_mono _ fun s _ => ENNReal.ofReal_le_ofReal (point _ s)).trans ?_
        simp only [ENNReal.ofReal_mul (exp_pos _).le, mean_mul]
        rw [← ENNReal.ofReal_mul (exp_pos _).le (q := G)]
        gcongr
        exact inner _
    _ ≤ _ := by
        rw [mean_mul, mean_mul_const]
        refine (mul_le_mul_right (mul_le_mul_left outer _) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul' (mul_nonneg (exp_pos _).le hG), ← ENNReal.ofReal_mul (exp_pos _).le, exp_add (b * _)]
        congr 1; simp only [X]; ring

end Glaze.Game.Grid.Narrow
