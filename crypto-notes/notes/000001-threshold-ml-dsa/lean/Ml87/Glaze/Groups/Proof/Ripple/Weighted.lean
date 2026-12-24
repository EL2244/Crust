import Ml87.Glaze.Groups.Proof.Ripple.Defs
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Weighted` for keys on small groups.
/-! # Masses near a multiple of a distribution, off a rare set -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
variable {Y : Type}

/-- Minkowski's inequality, for a sum against weights. -/
theorem sum_moment (p : Y → ℝ≥0∞) (I : Finset ℕ) {a b : ℕ → ℝ} {G : ℕ → Y → ℝ} {c : ℝ≥0∞} (s : ℕ) (ha : ∀ k ∈ I, 0 ≤ a k) (hb : ∀ k ∈ I, 0 < b k) (hG : ∀ k ∈ I, ∀ y, 0 ≤ G k y)
    (T0 : 0 < ∑ k ∈ I, a k * b k) (h : ∀ k ∈ I, ∑' y, p y * .ofReal (G k y ^ s) ≤ c * .ofReal (b k ^ s)) :
    ∑' y, p y * .ofReal ((∑ k ∈ I, a k * G k y) ^ s) ≤ c * .ofReal ((∑ k ∈ I, a k * b k) ^ s) := by
  set T := ∑ k ∈ I, a k * b k with hT
  have w0 (k) (hk : k ∈ I) : 0 ≤ a k * b k / T := by have := ha k hk; have := hb k hk; positivity
  have w1 : ∑ k ∈ I, a k * b k / T = 1 := by rw [← sum_div, div_self T0.ne']
  have u0 (k) (hk : k ∈ I) : 0 ≤ T ^ s * (a k * b k / T) / b k ^ s := by have := w0 k hk; have := hb k hk; positivity
  have pt (y) : ENNReal.ofReal ((∑ k ∈ I, a k * G k y) ^ s) ≤ ∑ k ∈ I, .ofReal (T ^ s * (a k * b k / T) / b k ^ s) * .ofReal (G k y ^ s) := by
    have j := Real.pow_arith_mean_le_arith_mean_pow I _ (fun k => G k y / b k) w0 w1 (fun k hk => div_nonneg (hG k hk y) (hb k hk).le) s
    have e : ∑ k ∈ I, a k * G k y = T * ∑ k ∈ I, a k * b k / T * (G k y / b k) := by
      rw [mul_sum]; exact sum_congr rfl fun k hk => by have := (hb k hk).ne'; field_simp
    rw [sum_congr rfl fun k hk => (ENNReal.ofReal_mul (u0 k hk)).symm, ← ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (u0 k hk) (pow_nonneg (hG k hk y) _), e, mul_pow]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left j (by positivity)).trans_eq ?_)
    rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [div_pow]; ring
  refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (pt y) _).trans ?_
  simp only [mul_sum, mul_left_comm (p _)]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [ENNReal.tsum_mul_left]
  refine (sum_le_sum fun k hk => mul_le_mul_right (h k hk) _).trans_eq ?_
  simp only [mul_left_comm _ c, ← mul_sum]
  rw [sum_congr rfl fun k hk => (ENNReal.ofReal_mul (u0 k hk)).symm, ← ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (u0 k hk) (pow_nonneg (hb k hk).le _),
    sum_congr rfl fun k hk => div_mul_cancel₀ _ (pow_pos (hb k hk) s).ne', ← mul_sum, w1, mul_one]
theorem point {α x τ : ℝ} (hα : 2 ≤ α) (hx : α * |x - 1| ≤ 1 / 200) (τ0 : 0 ≤ τ) (hτ : α * τ ≤ 1 / 100) :
    (x * (1 + τ)) ^ α ≤ 1 + α * (x - 1) + 0.502 * α ^ 2 * (x - 1) ^ 2 + 1.03 * α * τ := by
  have a0 : 0 ≤ α := by linarith
  have x1 : |x - 1| ≤ 1 / 2 := by nlinarith [abs_nonneg (x - 1)]
  have x0 : 0 < x := by have := (abs_le.1 x1).1; linarith
  have ht : |α * (x - 1)| ≤ 1 / 200 := by rwa [abs_mul, abs_of_nonneg a0]
  have q {t : ℝ} (h : |t| ≤ 1 / 100) : exp t ≤ 1 + t + t ^ 2 / 2 + 2 / 9 * |t| * t ^ 2 := by
    have b := (abs_le.1 (Real.exp_bound (x := t) (h.trans (by norm_num)) (n := 3) (by norm_num))).2
    rw [← sq_abs t]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at b
    norm_num at b
    rw [← sq_abs t] at b; linarith
  have e1 : x ^ α ≤ 1 + α * (x - 1) + 0.502 * (α * (x - 1)) ^ 2 := by
    rw [rpow_def_of_pos x0]
    refine (exp_le_exp.2 (show _ ≤ α * (x - 1) by nlinarith [log_le_sub_one_of_pos x0])).trans ((q (ht.trans (by norm_num))).trans ?_)
    nlinarith [sq_nonneg (α * (x - 1))]
  have p0 : 0 ≤ α * τ := by positivity
  have e2 : (1 + τ) ^ α ≤ 1 + 1.011 * (α * τ) := by
    rw [rpow_def_of_pos (by linarith)]
    refine (exp_le_exp.2 (show _ ≤ α * τ by nlinarith [log_le_sub_one_of_pos (show 0 < 1 + τ by linarith)])).trans ((q (by rwa [abs_of_nonneg p0])).trans ?_)
    rw [abs_of_nonneg p0]; nlinarith [mul_nonneg p0 p0]
  have u : 1 + α * (x - 1) + 0.502 * (α * (x - 1)) ^ 2 ≤ 1.006 := by
    obtain ⟨l, u⟩ := abs_le.1 ht; nlinarith
  rw [mul_rpow x0.le (by linarith)]
  refine (mul_le_mul e1 e2 (by positivity) ((rpow_nonneg x0.le _).trans e1)).trans ?_
  nlinarith
/-- A number within `1 + 2⁻⁸⁰` of `K (1 + e) q` is `K w q` for a `w` near `1 + e`. -/
theorem exists_near {r q : ℝ≥0∞} {K e : ℝ} (hK : 0 < K) (hq : q ≠ ⊤) (he : -1 ≤ e) (h : Within (.ofReal (1 + 2⁻¹ ^ 80)) r (.ofReal (K * (1 + e)) * q)) :
    ∃ w : ℝ, 0 ≤ w ∧ |w - 1| ≤ (1 + 2⁻¹ ^ 80) * |e| + 2⁻¹ ^ 80 ∧ r = .ofReal (K * w) * q := by
  have p : 0 ≤ 1 + e := by linarith
  by_cases q0 : q = 0
  · refine ⟨1, zero_le_one, by norm_num; positivity, ?_⟩
    have := h.1; rw [q0] at this ⊢; simpa using this
  have rt : r ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h.1
  have qp := ENNReal.toReal_pos q0 hq
  have u := ENNReal.toReal_mono (by finiteness) h.1
  have l := ENNReal.toReal_mono (by finiteness) h.2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 + 2⁻¹ ^ 80 by positivity), ENNReal.toReal_ofReal (show 0 ≤ K * (1 + e) by positivity)] at u l
  refine ⟨r.toReal / (K * q.toReal), by positivity, ?_, ?_⟩
  · have x0 : 0 ≤ r.toReal / (K * q.toReal) := by positivity
    set x := r.toReal / (K * q.toReal) with hx
    have ex : r.toReal = x * (K * q.toReal) := by rw [hx]; field_simp
    have kq : 0 < K * q.toReal := by positivity
    have u' : x ≤ (1 + 2⁻¹ ^ 80) * (1 + e) := le_of_mul_le_mul_right (by rw [← ex]; linarith) kq
    have l' : 1 + e ≤ (1 + 2⁻¹ ^ 80) * x := le_of_mul_le_mul_right (by rw [mul_assoc, ← ex]; linarith) kq
    have s0 : (0 : ℝ) ≤ 2⁻¹ ^ 80 := by positivity
    generalize (2 : ℝ)⁻¹ ^ 80 = δ at *
    have a := le_abs_self e; have b := neg_abs_le e
    rw [abs_le]; constructor
    · rcases le_total x 1 with c | c <;> nlinarith [mul_nonneg s0 (abs_nonneg e)]
    · nlinarith
  · rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal qp.le]
    rw [show K * (r.toReal / (K * q.toReal)) * q.toReal = r.toReal by field_simp, ENNReal.ofReal_toReal rt]

theorem weighted (Q : PMF Y) {R R' X : Y → ℝ≥0∞} {K α : ℝ} {m : ℕ} {ε : Y → ℝ} (B : Y → Prop) (hK : 0 < K) (hα : 2 ≤ α ∧ α ≤ 2 ^ 14) (hm : m ≤ 128)
    (near : ∀ y, ∃ e, -1 ≤ e ∧ |e| ≤ ε y ∧ Within (.ofReal (1 + 2⁻¹ ^ 80)) (R y) (.ofReal (K * (1 + e)) * Q y))
    (two : mean Q (fun y => .ofReal (ε y ^ 2)) ≤ .ofReal ((1.006 * 2 ^ (-40.5 : ℝ)) ^ 2)) (off : ∀ y, ¬ B y → ε y ≤ 2⁻¹ ^ 22)
    (rare : mean Q (fun y => ind (B y)) ≤ .ofReal (2⁻¹ ^ 190))
    (most : ∀ y, R' y ≤ .ofReal (1 + m * 2 ^ (-67.8 : ℝ)) * R y) (add : ∀ y, R' y ≤ R y + X y) (sum : ∑' y, X y ≤ .ofReal (K * (2.49 * m * 2⁻¹ ^ 77))) :
    ∃ Ξ : Y → ℝ≥0∞, mean Q (Ξ · ^ α) ≤ .ofReal (exp (α * price α m)) ∧ ∀ y, ¬ B y → R' y ≤ (∑' z, R z) * Q y * Ξ y := by
  choose e e0 he hw using near
  choose w w0 w1 w2 using fun y => exists_near hK (Q.apply_ne_top y) (e0 y) (hw y)
  have e1 := eps_le; have e2 := le_eps
  have t0 : (0 : ℝ) ≤ m * 2 ^ (-67.8 : ℝ) := by positivity
  have t1 : (m : ℝ) * 2 ^ (-67.8 : ℝ) ≤ 128 * 2⁻¹ ^ 67 :=
    mul_le_mul (by exact_mod_cast hm) (Glaze.Proof.two_rpow_le 67 (by norm_num)) (by positivity) (by norm_num)
  have a0 : 0 ≤ α := by linarith [hα.1]
  rw [price]
  generalize (2 : ℝ) ^ (-40.5 : ℝ) = ε₀ at *
  have p0 : 0 < ε₀ := lt_of_lt_of_le (by positivity) e2
  have add' (f g : Y → ℝ≥0∞) : mean Q (fun y => f y + g y) = mean Q f + mean Q g := by simp only [mean, mul_add, ENNReal.tsum_add]
  have σ : mean Q (fun y => .ofReal ((w y - 1) ^ 2)) ≤ .ofReal (1.0123 * ε₀ ^ 2) := by
    refine (mean_mono _ (g' := fun y => .ofReal 1.0002 * .ofReal (ε y ^ 2) + .ofReal (2⁻¹ ^ 140)) fun y _ => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← sq_abs]
      have a := (w1 y).trans (show _ ≤ 1.00001 * ε y + 2⁻¹ ^ 80 by have := he y; have := abs_nonneg (e y); norm_num; nlinarith)
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) a 2).trans ?_)
      have : ((2 : ℝ)⁻¹ ^ 80) ^ 2 * 10 ^ 5 ≤ 2⁻¹ ^ 140 := by norm_num
      generalize (2 : ℝ)⁻¹ ^ 80 = δ at *
      nlinarith [sq_nonneg (ε y / 100 - 101 * δ), sq_nonneg (ε y), sq_nonneg δ]
    · rw [add', mean_mul, mean_const]
      refine (add_le_add_left (mul_le_mul_right two _) _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have : (2 : ℝ)⁻¹ ^ 140 ≤ ε₀ ^ 2 / 10 ^ 5 := le_trans (by norm_num) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e2 2) (by norm_num))
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have s2 : ε₀ ^ 2 ≤ 2⁻¹ ^ 80 := (pow_le_pow_left₀ p0.le e1 2).trans (by norm_num)
  have fin : mean Q (fun y => .ofReal (w y)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (mean_mono _ (g' := fun y => .ofReal 2 + .ofReal ((w y - 1) ^ 2)) fun y _ => ?_)
    · rw [add', mean_const]; exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ne_top_of_le_ne_top ENNReal.ofReal_ne_top σ⟩
    · rw [← ENNReal.ofReal_add (by norm_num) (sq_nonneg _)]; exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w y - 2)])
  obtain ⟨μ, μ0, hμ⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ mean Q (fun y => .ofReal (w y)) = .ofReal μ := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal fin).symm⟩
  have μ1 : 1 - 2⁻¹ ^ 30 ≤ μ := by
    have a : mean Q (fun _ => .ofReal (1 - 2⁻¹ ^ 31)) ≤ mean Q fun y => .ofReal (w y) + .ofReal (2 ^ 29) * .ofReal ((w y - 1) ^ 2) := mean_mono _ fun y _ => by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (w0 y) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w y - 1 + 2⁻¹ ^ 30)])
    rw [mean_const, add', mean_mul, hμ] at a
    have b := a.trans (add_le_add_right (mul_le_mul_right σ _) _)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add μ0 (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
    norm_num at b s2 ⊢; linarith
  have μp : 0 < μ := lt_of_lt_of_le (by norm_num) μ1
  have tot : ∑' z, R z = .ofReal (K * μ) := by
    rw [ENNReal.ofReal_mul hK.le, ← hμ, ← mean_mul]
    exact tsum_congr fun y => by rw [w2, mul_comm, ENNReal.ofReal_mul hK.le]
  have Rt (y) : R y ≠ ⊤ := by rw [w2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top y)
  have R't (y) : R' y ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rt y)) (most y)
  have Xt (y) : X y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum y).trans sum)
  have wn (y) (hy : ¬ B y) : |w y - 1| ≤ 1.01 * 2⁻¹ ^ 22 := (w1 y).trans (by have := (he y).trans (off y hy); norm_num at this ⊢; linarith)
  let τ (y : Y) : ℝ := if R y = 0 ∨ B y then 0 else max 0 ((R' y).toReal / (R y).toReal - 1)
  have τ0 (y) : 0 ≤ τ y := by simp only [τ]; split_ifs; exacts [le_rfl, le_max_left ..]
  have τ1 (y) : τ y ≤ m * 2 ^ (-67.8 : ℝ) := by
    simp only [τ]; split_ifs with z
    · exact t0
    · refine max_le t0 ?_
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rt y)) (most y)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      rw [sub_le_iff_le_add', div_le_iff₀ (ENNReal.toReal_pos (not_or.1 z).1 (Rt y))]; exact this
  have T : mean Q (fun y => .ofReal (τ y)) ≤ .ofReal (2.5 * m * 2⁻¹ ^ 77) := by
    have pt (y) : Q y * .ofReal (τ y) ≤ .ofReal (0.999 * K)⁻¹ * X y := by
      simp only [τ]; split_ifs with z
      · simp
      have rp := ENNReal.toReal_pos (not_or.1 z).1 (Rt y)
      have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Rt y, Xt y⟩) (add y)
      rw [ENNReal.toReal_add (Rt y) (Xt y)] at a
      have wl : 0.999 ≤ w y := by have := (abs_le.1 (wn y (not_or.1 z).2)).1; norm_num at this ⊢; linarith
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
    have : (0 : ℝ) ≤ m * 2⁻¹ ^ 77 := by positivity
    rw [show (0.999 * K)⁻¹ * (K * (2.49 * m * 2⁻¹ ^ 77)) = 2.49 / 0.999 * (m * 2⁻¹ ^ 77) by field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) this
  refine ⟨fun y => if B y then 0 else .ofReal (w y / μ * (1 + τ y)), ?_, fun y hy => ?_⟩
  · have pt (y) : ENNReal.ofReal (μ ^ α) * (if B y then 0 else ENNReal.ofReal (w y / μ * (1 + τ y))) ^ α + .ofReal α ≤
        1 + .ofReal α * .ofReal (w y) + .ofReal (0.502 * α ^ 2) * .ofReal ((w y - 1) ^ 2) + .ofReal (1.03 * α) * .ofReal (τ y) + .ofReal α * ind (B y) := by
      split_ifs with hy
      · rw [ENNReal.zero_rpow_of_pos (by linarith [hα.1]), mul_zero, zero_add, ind_pos hy, mul_one]; exact le_add_self
      · have := τ0 y; have := w0 y
        have a := point hα.1 (x := w y) ((mul_le_mul hα.2 (wn y hy) (abs_nonneg _) (by norm_num)).trans (by norm_num)) (τ0 y)
          ((mul_le_mul hα.2 ((τ1 y).trans t1) (τ0 y) (by norm_num)).trans (by norm_num))
        rw [ind_neg hy, mul_zero, add_zero, ENNReal.ofReal_rpow_of_nonneg (by positivity) a0, ← ENNReal.ofReal_mul (by positivity), ← mul_rpow μ0 (by positivity),
          show μ * (w y / μ * (1 + τ y)) = w y * (1 + τ y) by field_simp, ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) a0, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have a := mean_mono Q fun y _ => pt y
    simp only [add', mean_mul, mean_const, hμ] at a
    have b := a.trans (add_le_add (add_le_add (add_le_add_right (mul_le_mul_right σ _) _) (mul_le_mul_right T _)) (mul_le_mul_right rare _))
    rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at b
    have bern : 1 + α * (μ - 1) ≤ μ ^ α := by simpa using one_add_mul_self_le_rpow_one_add (s := μ - 1) (by linarith) (p := α) (by linarith [hα.1])
    have low : 0.9999 ≤ 1 + α * (μ - 1) := by
      have : -(2 ^ 14 * 2⁻¹ ^ 30 : ℝ) ≤ α * (μ - 1) := by nlinarith [hα.2, mul_nonneg a0 (sub_nonneg.2 μ1)]
      norm_num at this ⊢; linarith
    have c := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top b
    rw [← ENNReal.ofReal_sub _ a0] at c
    refine (ENNReal.mul_le_mul_iff_right (a := .ofReal (μ ^ α)) (by simpa using rpow_pos_of_pos μp α) ENNReal.ofReal_ne_top).1 (c.trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul bern (add_one_le_exp _) (by positivity) (by positivity)))
    have k1 : α * 2⁻¹ ^ 190 ≤ α ^ 2 * ε₀ ^ 2 / 10 ^ 4 := by
      have : (2 : ℝ)⁻¹ ^ 190 ≤ ε₀ ^ 2 / 10 ^ 4 := le_trans (by norm_num) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e2 2) (by norm_num))
      nlinarith [mul_le_mul_of_nonneg_left this a0, mul_nonneg a0 (sq_nonneg ε₀), hα.1]
    have k2 : 0 ≤ α ^ 2 * ε₀ ^ 2 := by positivity
    have k3 : 0 ≤ α * (m * 2⁻¹ ^ 77) := by positivity
    have k4 := mul_le_mul_of_nonneg_right low (show 0 ≤ α * (0.51 * α * ε₀ ^ 2 + 8 * m * 2⁻¹ ^ 77) by positivity)
    nlinarith
  · have e : (∑' z, R z) * Q y * .ofReal (w y / μ * (1 + τ y)) = R y * .ofReal (1 + τ y) := by
      have := w0 y
      rw [tot, w2, ENNReal.ofReal_mul (p := w y / μ) (by positivity), ← show K * μ * (w y / μ) = K * w y by field_simp, ENNReal.ofReal_mul (p := K * μ) (by positivity)]
      ring
    simp only [if_neg hy]
    rw [e]
    by_cases z : R y = 0
    · exact (most y).trans (by rw [z]; simp)
    have rp := ENNReal.toReal_pos z (Rt y)
    rw [← ENNReal.ofReal_toReal (R't y), ← ENNReal.ofReal_toReal (Rt y), ← ENNReal.ofReal_mul rp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (R' y).toReal / (R y).toReal - 1 ≤ τ y := by simp only [τ, if_neg (not_or.2 ⟨z, hy⟩)]; exact le_max_right ..
    rw [← div_le_iff₀' rp]; linarith

end Glaze.Game.Joined.Rip
