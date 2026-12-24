import ExactSeeds.Filter.Proof.Rates
import ExactSeeds.Filter.Proof.Typical
/-! # Rational certificates for the rows

A certificate holds rational bounds on the exponentials, rates and peaks of a row. The kernel tests them, and the lemmas here turn them into the claims. -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof Real
open scoped BigOperators
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall

/-! ## Exponentials -/

def expLo (z : ℚ) : ℚ := ∑ i ∈ range 20, z ^ i / i.factorial
def expHi (z : ℚ) : ℚ := expLo z + z ^ 20 * (20 + 1) / (Nat.factorial 20 * 20)
theorem expLo_le {z : ℚ} (h : 0 ≤ z) : (expLo z : ℝ) ≤ exp z := by
  rw [expLo]; push_cast; exact sum_le_exp_of_nonneg (by exact_mod_cast h) 20
theorem le_expHi {z : ℚ} (h : 0 ≤ z) (h1 : z ≤ 1) : exp z ≤ (expHi z : ℝ) := by
  have := exp_bound' (x := z) (by exact_mod_cast h) (by exact_mod_cast h1) (n := 20) (by norm_num)
  rw [expHi, expLo]; push_cast at this ⊢; exact this
/-- The mean of the powers bounds the exponential of the sum. -/
theorem exp_sum_le {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → ℕ) {k E : ℝ} (h : exp (Fintype.card ι * k) ≤ E) :
    exp (k * ∑ i, (z i : ℝ)) ≤ 𝔼 i, E ^ z i := by
  have n0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have := convexOn_exp.map_sum_le (t := univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (p := fun i => z i * (Fintype.card ι * k))
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ n0.ne']) fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul, ← mul_sum, ← sum_mul] at this
  rw [show (Fintype.card ι : ℝ)⁻¹ * ((∑ i, (z i : ℝ)) * (Fintype.card ι * k)) = k * ∑ i, (z i : ℝ) by field_simp] at this
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  refine this.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
  rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le h _

/-! ## Certificates -/

/-- `x(e)` as a natural number. -/
def xn (r : ℕ) (e : ℤ) : ℕ := (x r e).toNat
theorem xn_cast (r : ℕ) (e : ℤ) : (xn r e : ℝ) = (x r e : ℤ) := by
  rw [xn, ← Int.cast_natCast, Int.toNat_of_nonneg (x_nonneg r e)]
/-- Bounds on the rates of a radius and form. -/
structure RateCert where (r : ℕ) (both : Bool) (w w' a a' b b' k : ℚ)
/-- The tests on them. -/
def RateCert.Ok (c : RateCert) : Prop :=
  let d : ℚ := 1 - 1 / 10 ^ 9
  let u : ℚ := if c.both then (523383 / (523776 - 2 * c.r)) ^ 1536 else (16 * 523383 / 8380417) ^ 1536
  let v : ℚ := (1048183 / (1048576 - 2 * c.r)) ^ 1280
  let m : ℚ := if c.both then (16 * (523776 - 2 * c.r) / 8380417) ^ 1536 else 1
  c.r ≤ 196 ∧ treeUp (1024 - 2 * c.r) (523776 - 2 * c.r) (6 * 256) 26 [(8, 8), (16, 9), (32, 11), (64, 12), (256, 17)]
    [(256, 17), (512, 20), (768, 23), (1024, 25), (1280, 26)] * 10 ^ 9 ≤ 2 ^ 100 ∧
  0 < c.w ∧ c.w ≤ m * d ∧ m ≤ c.w' ∧ 0 < c.a ∧ c.a ≤ u * d ∧ u ≤ c.a' * d ∧ c.a' < 1 ∧ 0 < c.b ∧ c.b ≤ v * d ∧ v ≤ c.b' ∧ c.b' < 1 ∧
  c.k ≤ c.w * (1 - 2 * c.r / 1048576) ^ 1280
instance (c : RateCert) : Decidable c.Ok := by unfold RateCert.Ok; infer_instance
structure RateCert.Holds (c : RateCert) (ρ : Row) : Prop where
  (w : c.w ≤ kW design ρ) (w' : kW design ρ ≤ c.w') (a : c.a ≤ aW design ρ) (a' : aW design ρ ≤ c.a') (b : c.b ≤ aY design ρ)
  (b' : aY design ρ ≤ c.b') (k : c.k ≤ stays design ρ) (a0 : (0 : ℝ) < c.a) (a1 : (c.a' : ℝ) < 1) (b0 : (0 : ℝ) < c.b) (b1 : (c.b' : ℝ) < 1)
theorem delta_small : design.delta ≤ 1 / 10 ^ 9 := designDelta.2.trans (by norm_num)
theorem between {lo hi m δ : ℝ} (p : 0 ≤ m) (h1 : lo ≤ m * (1 - 1 / 10 ^ 9)) (h2 : m ≤ hi) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 10 ^ 9) :
    lo ≤ m * (1 - δ) ∧ m * (1 - δ) ≤ hi := by constructor <;> nlinarith
theorem between' {lo hi u m δ δ' : ℝ} (p : 0 ≤ m) (l0 : 0 < lo) (h1 : lo ≤ u * (1 - 1 / 10 ^ 9)) (h2 : u ≤ hi * (1 - 1 / 10 ^ 9)) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1 / 10 ^ 9) (e0 : 0 ≤ δ') (e1 : δ' ≤ 1 / 10 ^ 9) :
    lo * (m * (1 - δ')) ≤ u * m * (1 - δ) ∧ u * m * (1 - δ) ≤ hi * (m * (1 - δ')) := by
  have u0 : 0 < u := by nlinarith
  have h0 : 0 < hi := by nlinarith
  rw [mul_left_comm, mul_left_comm hi, mul_comm u, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) p, mul_le_mul_of_nonneg_left (by nlinarith) p⟩
theorem between₂ {lo hi m δ δ' : ℝ} (p : 0 ≤ m) (h1 : lo ≤ m * (1 - 1 / 10 ^ 9)) (h2 : m ≤ hi) (d0 : 0 ≤ δ) (e0 : 0 ≤ δ')
    (d1 : δ + δ' ≤ 1 / 10 ^ 9) : lo ≤ m * (1 - δ) * (1 - δ') ∧ m * (1 - δ) * (1 - δ') ≤ hi := by
  have := between (δ := δ + δ' - δ * δ') p h1 h2 (by nlinarith) (by nlinarith [mul_nonneg d0 e0])
  rwa [show m * (1 - δ) * (1 - δ') = m * (1 - (δ + δ' - δ * δ')) by ring]
theorem RateCert.holds {c : RateCert} (h : c.Ok) {ρ : Row} (hr : ρ.r = c.r) (hb : ρ.both = c.both) : c.Holds ρ := by
  obtain ⟨r1, tree, h⟩ := h
  have r2 : (c.r : ℝ) ≤ 196 := by exact_mod_cast r1
  have r0 : (0 : ℝ) ≤ c.r := Nat.cast_nonneg _
  have t := rate_tree_le_up (n := 6) (J := 26) (a := 1024 - 2 * c.r) (b := 523776 - 2 * c.r) (by decide)
    [(8, 8), (16, 9), (32, 11), (64, 12), (256, 17)] [(256, 17), (512, 20), (768, 23), (1024, 25), (1280, 26)]
    (by omega) (by omega) (by decide) (by decide)
  have t1 : design.low.rate ((1024 - 2 * c.r) / (523776 - 2 * c.r)) ≤ 1 / 10 ^ 9 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at t
    push_cast at t
    refine le_trans t ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast tree
  have t0 : 0 ≤ design.low.rate ((1024 - 2 * c.r) / (523776 - 2 * c.r)) :=
    rate_nonneg _ (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
  have d1 := rate_nonneg design.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have d2 := rate_nonneg design.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have d3 := rate_nonneg design.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  have dd := delta_small
  rw [Slots.delta] at dd
  have hq : (q : ℝ) = 8380417 := by norm_num [q]
  have y0 : 0 < kY ρ := by rw [kY, hr]; exact pow_pos (by linarith) _
  have g : (0 : ℝ) < 523776 - 2 * c.r := by linarith
  have g' : (0 : ℝ) < 1048576 - 2 * c.r := by linarith
  simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ), apply_ite ((↑) : ℚ → ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_sub,
    Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero, Rat.cast_natCast] at h
  obtain ⟨w0, w1, w2, a0, a1, a2, a3, b0, b1, b2, b3, k1⟩ := h
  have hw : c.w ≤ kW design ρ ∧ kW design ρ ≤ c.w' := by
    by_cases e : c.both = true
    · rw [if_pos e] at w1 w2
      have p : (0 : ℝ) ≤ (16 * (523776 - 2 * c.r) / 8380417) ^ 1536 := pow_nonneg (div_nonneg (mul_pos (by norm_num) g).le (by norm_num)) _
      rw [kW_both _ (hr ▸ r1) (hb ▸ e), hr, hq]
      exact between p w1 w2 t0 t1
    · rw [if_neg e] at w1 w2
      rw [kW_alone _ (hb ▸ e)]
      exact ⟨w1.trans (by norm_num), w2⟩
  have s0 : 0 < kW design ρ := w0.trans_le hw.1
  have ha : c.a ≤ aW design ρ ∧ aW design ρ ≤ c.a' := by
    by_cases e : c.both = true
    · rw [if_pos e] at a1 a2
      have m0 : (0 : ℝ) < (16 * (523776 - 2 * c.r) / q) ^ 1536 := pow_pos (div_pos (mul_pos (by norm_num) g) (by rw [hq]; norm_num)) _
      have e' : (16 * 523383 / q : ℝ) ^ 1536 = (523383 / (523776 - 2 * c.r)) ^ 1536 * (16 * (523776 - 2 * c.r) / q) ^ 1536 := by
        rw [← mul_pow]; congr 1; field_simp
      rw [aW, if_pos (hb ▸ e), odds_low _ (hr ▸ r1) (hb ▸ e), stays_eq _ (hr ▸ r1), mul_div_mul_right _ _ y0.ne', le_div_iff₀ s0,
        div_le_iff₀ s0, kW_both _ (hr ▸ r1) (hb ▸ e), hr, e']
      exact between' m0.le a0 a1 a2 d1 (le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right d2) d3) dd) t0 t1
    · rw [if_neg e] at a1 a2
      have := between' zero_le_one a0 a1 a2 le_rfl (by norm_num) le_rfl (by norm_num)
      rw [sub_zero, mul_one, mul_one, mul_one, mul_one, mul_one] at this
      rw [aW, if_neg (hb ▸ e), hq]
      exact this
  have hy : c.b ≤ aY design ρ ∧ aY design ρ ≤ c.b' := by
    have v0 : (0 : ℝ) < (1048183 / (1048576 - 2 * c.r)) ^ 1280 := pow_pos (div_pos (by norm_num) g') _
    have e' : (1048183 / 1048576 : ℝ) ^ 1280 = (1048183 / (1048576 - 2 * c.r)) ^ 1280 * kY ρ := by
      rw [kY, hr, ← mul_pow]; congr 1; field_simp
    rw [aY, odds_nonce _ (hr ▸ r1), stays_eq _ (hr ▸ r1), mul_div_mul_left _ _ s0.ne', e', mul_right_comm _ (kY ρ), mul_right_comm _ (kY ρ),
      mul_div_cancel_right₀ _ y0.ne']
    exact between₂ v0.le b1 b2 d2 d3 (le_trans (add_le_add_left (le_add_of_nonneg_left d1) _) dd)
  refine ⟨hw.1, hw.2, ha.1, ha.2, hy.1, hy.2, ?_, a0, a3, b0, b3⟩
  rw [stays_eq _ (hr ▸ r1)]
  exact k1.trans (by rw [← hr]; exact mul_le_mul_of_nonneg_right hw.1 y0.le)
end ExactSeeds.Filter.Proof
