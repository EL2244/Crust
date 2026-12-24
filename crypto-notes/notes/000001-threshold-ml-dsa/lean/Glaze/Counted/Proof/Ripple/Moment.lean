import Glaze.Joined.Proof.Ripple.Weighted
import Glaze.Counted.Statement.Ripple
/-! # The moment of one release, with letters -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Classical Real JointTest JointTest.Proof Glaze.Game.Prem
open scoped ENNReal
variable {Y : Type}

/-- Taylor's theorem for a power, near one. -/
theorem taylor {α δ x : ℝ} (hα : 2 ≤ α) (d1 : δ < 1) (hx : |x - 1| ≤ δ) : x ^ α ≤ 1 + α * (x - 1) + α ^ 2 / 2 * (1 + δ) ^ α * (x - 1) ^ 2 := by
  have d0 : 0 ≤ δ := (abs_nonneg _).trans hx
  set G := (1 + δ) ^ α with hG
  have G1 : 1 ≤ G := one_le_rpow (by linarith) (by linarith)
  let g (y : ℝ) : ℝ := 1 + α * (y - 1) + α ^ 2 / 2 * G * (y - 1) ^ 2 - y ^ α
  have der (y : ℝ) : HasDerivAt g (α * (1 + α * G * (y - 1) - y ^ (α - 1))) y := by
    have a := ((hasDerivAt_id y).sub_const 1).const_mul α
    have b := (((hasDerivAt_id y).sub_const 1).pow 2).const_mul (α ^ 2 / 2 * G)
    exact (((a.const_add 1).add b).sub (hasDerivAt_rpow_const (x := y) (p := α) (.inr (by linarith)))).congr_deriv (by simp; ring)
  have cont (s : Set ℝ) : ContinuousOn g s := fun y _ => (der y).continuousAt.continuousWithinAt
  have diff (s : Set ℝ) : DifferentiableOn ℝ g s := fun y _ => (der y).differentiableAt.differentiableWithinAt
  have one : g 1 = 0 := by simp [g]
  obtain ⟨l, u⟩ := abs_le.1 hx
  refine sub_nonneg.1 (one.ge.trans ?_ : 0 ≤ g x)
  rcases le_total 1 x with c | c
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (1 + δ)) (cont _) (diff _) (fun y hy => ?_) ⟨le_rfl, by linarith⟩ ⟨c, by linarith⟩ c
    obtain ⟨y1, y2⟩ := interior_subset hy
    have y0 : 0 < y := by linarith
    have b := one_add_mul_self_le_rpow_one_add (s := y⁻¹ - 1) (by linarith [inv_pos.2 y0]) (p := α - 1) (by linarith)
    rw [add_sub_cancel, inv_rpow y0.le] at b
    have p0 := rpow_pos_of_pos y0 (α - 1)
    have p1 : y ^ (α - 1) ≤ G := (rpow_le_rpow_of_exponent_le y1 (by linarith)).trans (rpow_le_rpow y0.le y2 (by linarith))
    have i1 : 1 - y⁻¹ ≤ y - 1 := by have := mul_inv_cancel₀ y0.ne'; nlinarith [sq_nonneg (y - 1), inv_pos.2 y0, sq_nonneg (y⁻¹ - 1)]
    have i0 : 0 ≤ 1 - y⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ y1)
    have := mul_le_mul_of_nonneg_left b p0.le
    rw [mul_inv_cancel₀ p0.ne'] at this
    have q : y ^ (α - 1) * ((α - 1) * (1 - y⁻¹)) ≤ G * (α * (y - 1)) := mul_le_mul p1 (mul_le_mul (by linarith) i1 i0 (by linarith)) (mul_nonneg (by linarith) i0) (by linarith)
    rw [(der y).deriv]
    exact mul_nonneg (by linarith) (by nlinarith)
  · refine antitoneOn_of_deriv_nonpos (convex_Icc (1 - δ) 1) (cont _) (diff _) (fun y hy => ?_) ⟨by linarith, c⟩ ⟨by linarith, le_rfl⟩ c
    obtain ⟨y1, y2⟩ := interior_subset hy
    have b := one_add_mul_self_le_rpow_one_add (s := y - 1) (by linarith) (p := α - 1) (by linarith)
    rw [add_sub_cancel] at b
    rw [(der y).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    nlinarith [mul_nonneg (sub_nonneg.2 y2) (show 0 ≤ α * G - (α - 1) by nlinarith)]
theorem mean_plus (Q : PMF Y) (f g : Y → ℝ≥0∞) : mean Q (fun y => f y + g y) = mean Q f + mean Q g := by simp only [mean, mul_add, ENNReal.tsum_add]
theorem cut_le {h : ℕ} (hh : h ≤ 128) : (h : ℝ) * 2 ^ (-67.8 : ℝ) ≤ 128 * 2⁻¹ ^ 67 :=
  mul_le_mul (by exact_mod_cast hh) (Glaze.Proof.two_rpow_le 67 (by norm_num)) (by positivity) (by norm_num)
theorem moment : Moment := by
  intro Y Q Ξ τ α ε β p ϖ h a1 a2 b0 b1 p0 w0 hh near first second cut small
  have a0 : 0 ≤ α := by linarith
  have d1 : 1.01 * β < 1 := by norm_num at b1 ⊢; linarith
  set G := (1 + 1.01 * β) ^ α with hG
  have G0 : 0 ≤ G := by positivity
  have pt (y) : ENNReal.ofReal ((Ξ y * (1 + τ y)) ^ α) + .ofReal α ≤ 1 + .ofReal α * .ofReal (Ξ y) + .ofReal (α ^ 2 / 2 * G) * .ofReal ((Ξ y - 1) ^ 2) + .ofReal (1.0001 * α * G) * .ofReal (τ y) := by
    obtain ⟨t0, t1⟩ := cut y
    obtain ⟨l, u⟩ := abs_le.1 (near y)
    have x0 : 0 ≤ Ξ y := by linarith
    have s1 : α * τ y ≤ 1 / 10 ^ 4 := (mul_le_mul a2 (t1.trans (cut_le hh)) t0 (by norm_num)).trans (by norm_num)
    have s0 : 0 ≤ α * τ y := by positivity
    have e : (1 + τ y) ^ α ≤ 1 + 1.0001 * (α * τ y) := by
      refine (rpow_le_rpow (by linarith) (by linarith [add_one_le_exp (τ y)] : _ ≤ exp (τ y)) a0).trans ?_
      rw [← exp_mul, mul_comm (τ y)]
      have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := α * τ y) (by rw [abs_of_nonneg s0]; linarith))).2
      nlinarith
    have t := taylor a1 d1 (near y)
    rw [← hG] at t
    have m : Ξ y ^ α ≤ G := rpow_le_rpow x0 (by linarith) a0
    have := mul_le_mul_of_nonneg_left e (rpow_nonneg x0 α)
    have := mul_le_mul_of_nonneg_right m s0
    rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) a0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), mul_rpow x0 (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have a := mean_mono Q fun y _ => pt y
  simp only [mean_plus, mean_mul, mean_const] at a
  have b := a.trans (add_le_add (add_le_add (add_le_add_right (mul_le_mul_right first _) _) (mul_le_mul_right second _)) (mul_le_mul_right small _))
  rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at b
  have c := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top b
  rw [← ENNReal.ofReal_sub _ a0] at c
  refine c.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))
  rw [price, ← hG]
  have : 0 ≤ α ^ 2 * G * ε ^ 2 := by positivity
  have : 0 ≤ α * G * (ϖ * h * 2⁻¹ ^ 77) := by positivity
  nlinarith
/-- A number within `1 + δ` of `K (1 + e) q` is `K w q` for a `w` near `1 + e`. -/
theorem exists_close {r q : ℝ≥0∞} {K e δ : ℝ} (hK : 0 < K) (s0 : 0 ≤ δ) (hq : q ≠ ⊤) (he : -1 ≤ e) (h : Within (.ofReal (1 + δ)) r (.ofReal (K * (1 + e)) * q)) :
    ∃ w : ℝ, 0 ≤ w ∧ |w - 1| ≤ (1 + δ) * |e| + δ ∧ r = .ofReal (K * w) * q := by
  have p : 0 ≤ 1 + e := by linarith
  by_cases q0 : q = 0
  · refine ⟨1, zero_le_one, by norm_num; positivity, ?_⟩
    have := h.1; rw [q0] at this ⊢; simpa using this
  have rt : r ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h.1
  have qp := ENNReal.toReal_pos q0 hq
  have u := ENNReal.toReal_mono (by finiteness) h.1
  have l := ENNReal.toReal_mono (by finiteness) h.2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + δ by positivity), ENNReal.toReal_ofReal (show 0 ≤ K * (1 + e) by positivity)] at u l
  refine ⟨r.toReal / (K * q.toReal), by positivity, ?_, ?_⟩
  · have x0 : 0 ≤ r.toReal / (K * q.toReal) := by positivity
    set x := r.toReal / (K * q.toReal) with hx
    have ex : r.toReal = x * (K * q.toReal) := by rw [hx]; field_simp
    have kq : 0 < K * q.toReal := by positivity
    have u' : x ≤ (1 + δ) * (1 + e) := le_of_mul_le_mul_right (by rw [← ex]; linarith) kq
    have l' : 1 + e ≤ (1 + δ) * x := le_of_mul_le_mul_right (by rw [mul_assoc, ← ex]; linarith) kq
    have a := le_abs_self e; have b := neg_abs_le e
    rw [abs_le]; constructor
    · rcases le_total x 1 with c | c <;> nlinarith [mul_nonneg s0 (abs_nonneg e)]
    · nlinarith
  · rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal qp.le]
    rw [show K * (r.toReal / (K * q.toReal)) * q.toReal = r.toReal by field_simp, ENNReal.ofReal_toReal rt]
theorem weighs : Weighs := by
  intro Y Q R R' X e K α ε β δ p ϖ m hK a1 a2 e0 e1 b1 d0 d1 p0 v0 hm near two rare cut sum
  choose w w0 w1 w2 using fun y => exists_close hK d0 (Q.apply_ne_top y) (near y).1 (near y).2
  have b1' : β ≤ 1 / 1024 := b1.trans (by norm_num)
  have d2 : δ ≤ 1 / 10 ^ 9 := by linarith
  have t0 : (0 : ℝ) ≤ m * 2 ^ (-67.8 : ℝ) := by positivity
  have σ : mean Q (fun y => .ofReal ((w y - 1) ^ 2)) ≤ .ofReal (1.0003 * ε ^ 2) := by
    refine (mean_mono _ (g' := fun y => .ofReal 1.00011 * .ofReal (e y ^ 2) + .ofReal (10001 * δ ^ 2)) fun y _ => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← sq_abs, ← sq_abs (e y)]
      have a := (w1 y).trans (show _ ≤ 1.000001 * |e y| + δ by have := abs_nonneg (e y); nlinarith)
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) a 2).trans ?_)
      nlinarith [sq_nonneg (1.000001 * |e y| / 100 - 100 * δ), sq_nonneg (|e y|)]
    · rw [mean_plus, mean_mul, mean_const]
      refine (add_le_add_left (mul_le_mul_right two _) _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have := pow_le_pow_left₀ d0 d1 2
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ε])
  have side {f g : Y → ℝ} (g0 : ∀ y, 0 ≤ g y) (h : ∀ y, f y - g y ≤ |w y - 1|) : mean Q (.ofReal <| f ·) ≤ mean Q (.ofReal <| g ·) + .ofReal (1.001 * ε) := by
    refine (mean_mono _ (g' := fun y => .ofReal (g y) + (.ofReal (ε / 2) + .ofReal (2 * ε)⁻¹ * .ofReal ((w y - 1) ^ 2))) fun y _ => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (g0 y) (by positivity), ← sq_abs]
      refine ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add'.1 (h y)).trans (add_le_add_right ?_ _))
      rw [← sub_le_iff_le_add', le_inv_mul_iff₀ (by positivity)]; nlinarith [sq_nonneg (|w y - 1| - ε)]
    · rw [mean_plus, mean_plus, mean_mul, mean_const]
      refine add_le_add_right ((add_le_add_right (mul_le_mul_right σ _) _).trans ?_) _
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 * ε)⁻¹ * (1.0003 * ε ^ 2) = 1.0003 * ε / 2 by field_simp]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have up := side (f := w) (g := fun _ => 1) (fun _ => zero_le_one) fun y => le_abs_self _
  have down := side (f := fun _ => 1) (g := w) w0 fun y => by rw [abs_sub_comm]; exact le_abs_self _
  rw [mean_const, ← ENNReal.ofReal_add zero_le_one (by positivity)] at up
  obtain ⟨μ, μ0, hμ⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ mean Q (fun y => .ofReal (w y)) = .ofReal μ := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top up)).symm⟩
  rw [hμ, ENNReal.ofReal_le_ofReal_iff (by positivity)] at up
  rw [mean_const, hμ, ← ENNReal.ofReal_add μ0 (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at down
  have μ1 : 0.99999 ≤ μ := by linarith
  have μp : 0 < μ := by linarith
  have tot : ∑' z, R z = .ofReal (K * μ) := by
    rw [ENNReal.ofReal_mul hK.le, ← hμ, ← mean_mul]
    exact tsum_congr fun y => by rw [w2, mul_comm, ENNReal.ofReal_mul hK.le]
  have Rt (y) : R y ≠ ⊤ := by rw [w2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top y)
  have R't (y) : R' y ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rt y)) (cut y).1
  have Xt (y) : X y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum y).trans sum)
  have wn (y) (hy : ¬ β < |e y|) : |w y - 1| ≤ 1.000002 * β := (w1 y).trans (by have := not_lt.1 hy; have := abs_nonneg (e y); nlinarith)
  let τ (y : Y) : ℝ := if R y = 0 ∨ β < |e y| then 0 else max 0 ((R' y).toReal / (R y).toReal - 1)
  let Ξ (y : Y) : ℝ := if β < |e y| then 1 else w y / μ
  have τ0 (y) : 0 ≤ τ y := by simp only [τ]; split_ifs; exacts [le_rfl, le_max_left ..]
  have Ξ0 (y) : 0 ≤ Ξ y := by simp only [Ξ]; split_ifs; exacts [zero_le_one, div_nonneg (w0 y) μ0]
  have τ1 (y) : τ y ≤ m * 2 ^ (-67.8 : ℝ) := by
    simp only [τ]; split_ifs with z
    · exact t0
    · refine max_le t0 ?_
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rt y)) (cut y).1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      rw [sub_le_iff_le_add', div_le_iff₀ (ENNReal.toReal_pos (not_or.1 z).1 (Rt y))]; exact this
  have T : mean Q (fun y => .ofReal (τ y)) ≤ .ofReal (0.999 * ϖ * m * 2⁻¹ ^ 77) := by
    have pt (y) : Q y * .ofReal (τ y) ≤ .ofReal (0.998 * K)⁻¹ * X y := by
      simp only [τ]; split_ifs with z
      · simp
      have rp := ENNReal.toReal_pos (not_or.1 z).1 (Rt y)
      have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Rt y, Xt y⟩) (cut y).2
      rw [ENNReal.toReal_add (Rt y) (Xt y)] at a
      have wl : 0.998 ≤ w y := by have := (abs_le.1 (wn y (not_or.1 z).2)).1; linarith
      have r : (R y).toReal = K * w y * (Q y).toReal := by rw [w2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have b : max 0 ((R' y).toReal / (R y).toReal - 1) ≤ (X y).toReal / (R y).toReal :=
        max_le (by positivity) (by rw [div_sub_one rp.ne']; gcongr; linarith)
      rw [← ENNReal.ofReal_toReal (Q.apply_ne_top y), ← ENNReal.ofReal_toReal (Xt y), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
      have q0 : 0 < (Q y).toReal := by
        by_contra c
        rw [le_antisymm (not_lt.1 c) ENNReal.toReal_nonneg, mul_zero] at r; exact rp.ne' r
      rw [r, show (Q y).toReal * ((X y).toReal / (K * w y * (Q y).toReal)) = (w y * K)⁻¹ * (X y).toReal by field_simp]
      gcongr
    refine (ENNReal.tsum_le_tsum pt).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right sum _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) ≤ ϖ * m * 2⁻¹ ^ 77 := by positivity
    rw [show (0.998 * K)⁻¹ * (K * (0.99 * ϖ * m * 2⁻¹ ^ 77)) = 0.99 / 0.998 * (ϖ * m * 2⁻¹ ^ 77) by field_simp]
    nlinarith
  have spread : mean Q (fun y => .ofReal ((w y - μ) ^ 2)) ≤ .ofReal (1.0003 * ε ^ 2) := by
    have pt (y) : ENNReal.ofReal ((w y - μ) ^ 2) + .ofReal (2 * μ) * .ofReal (w y) + 1 = .ofReal ((w y - 1) ^ 2) + .ofReal 2 * .ofReal (w y) + .ofReal (μ ^ 2) := by
      have := w0 y
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have a := congrArg (mean Q) (funext pt)
    simp only [mean_plus, mean_mul, mean_const, hμ] at a
    rw [add_assoc, add_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at a
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (a.le.trans (add_le_add σ (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (μ - 1)]))))
  refine ⟨fun y => .ofReal (Ξ y * (1 + τ y)), le_trans (le_of_eq (mean_congr _ fun y _ => ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Ξ0 y) (by linarith [τ0 y])) (by linarith)))
    (moment Y Q Ξ τ α ε β p ϖ m a1 a2 (by linarith) b1 p0 v0 hm (fun y => ?_) ?_ ?_ (fun y => ⟨τ0 y, τ1 y⟩) T), fun y hy => ?_⟩
  · simp only [Ξ]; split_ifs with c
    · rw [sub_self, abs_zero]; linarith
    · obtain ⟨l, u⟩ := abs_le.1 (wn y c)
      rw [div_sub_one μp.ne', abs_div, abs_of_pos μp, div_le_iff₀ μp, abs_le]
      constructor <;> nlinarith
  · refine (mean_mono _ (g' := fun y => .ofReal μ⁻¹ * .ofReal (w y) + ind (β < |e y|)) fun y _ => ?_).trans ?_
    · simp only [Ξ]; split_ifs with c
      · rw [ind_pos c, ENNReal.ofReal_one]; exact le_add_self
      · rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]; exact le_self_add
    · rw [mean_plus, mean_mul, hμ, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ μp.ne', ENNReal.ofReal_add zero_le_one p0]
      exact add_le_add_right rare _
  · refine (mean_mono _ (g' := fun y => .ofReal (μ ^ 2)⁻¹ * .ofReal ((w y - μ) ^ 2)) fun y _ => ?_).trans ?_
    · simp only [Ξ]; split_ifs with c
      · simp
      · rw [← ENNReal.ofReal_mul (by positivity), div_sub_one μp.ne', div_pow, div_eq_inv_mul]
    · rw [mean_mul]
      refine (mul_le_mul_right spread _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ μ ^ 2 - 0.9999 by nlinarith)]
  · have hy := not_lt.2 hy
    have q : (∑' z, R z) * Q y * .ofReal (w y / μ * (1 + τ y)) = R y * .ofReal (1 + τ y) := by
      have := w0 y
      rw [tot, w2, ENNReal.ofReal_mul (p := w y / μ) (by positivity), ← show K * μ * (w y / μ) = K * w y by field_simp, ENNReal.ofReal_mul (p := K * μ) (by positivity)]
      ring
    simp only [Ξ, if_neg hy]
    rw [q]
    by_cases z : R y = 0
    · exact (cut y).1.trans (by rw [z]; simp)
    have rp := ENNReal.toReal_pos z (Rt y)
    rw [← ENNReal.ofReal_toReal (R't y), ← ENNReal.ofReal_toReal (Rt y), ← ENNReal.ofReal_mul rp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (R' y).toReal / (R y).toReal - 1 ≤ τ y := by simp only [τ, if_neg (not_or.2 ⟨z, hy⟩)]; exact le_max_right ..
    rw [← div_le_iff₀' rp]; linarith

end Glaze.Game.Joined.Counted
