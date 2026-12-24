import Mathlib

/-! # Positive mixtures of exponentials above an exponential, checked by computing

`cell` tests that a mixture `Σ c e^(l g)` lies above the exponential of a line on an interval. It reads lower bounds on `exp`
at the midpoint and the tangents there. `covers` joins such tests along a list of points, for a convex exponent. -/
namespace Common.Spectrum
open Real

/-- Evaluates a number and passes it on. -/
def forceN {α : Type} (k : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f n) (Nat.add k 1)
theorem forceN_eq {α : Type} (k : ℕ) (f : ℕ → α) : forceN k f = f k := rfl
/-- Evaluates a rational and passes it on. -/
def forceQ {α : Type} (q : ℚ) (f : ℚ → α) : α := match q with
  | ⟨n, d, a, b⟩ => forceN n.natAbs fun _ => forceN d fun _ => f ⟨n, d, a, b⟩
theorem forceQ_eq {α : Type} (q : ℚ) (f : ℚ → α) : forceQ q f = f q := rfl

/-- The scale of fixed-point numbers. -/
def unit : ℕ := 3 ^ 160
/-- `n` squarings, each rounded down. -/
def squared (n : ℕ) : ℕ → ℕ := Nat.rec (fun v => v) (fun _ ih v => forceN (Nat.div (Nat.mul v v) unit) ih) n
/-- A lower bound on `e^x`, on the scale. -/
def expLo (x : ℚ) : ℕ := forceN ⌊(1 + x / 2 ^ 32) * unit⌋.toNat (squared 32)

theorem unit_pos : (0 : ℝ) < unit := by unfold unit; positivity
theorem squared_le (n : ℕ) : ∀ (v : ℕ) (y : ℝ), v ≤ exp y * unit → squared n v ≤ exp (2 ^ n * y) * unit := by
  induction n with
  | zero => intro v y h; simpa [squared] using h
  | succ n ih =>
    intro v y h
    have e : squared (n + 1) v = squared n (v * v / unit) := forceN_eq (v * v / unit) (squared n)
    rw [e, pow_succ, mul_assoc]
    refine ih _ _ (Nat.cast_div_le.trans ?_)
    rw [div_le_iff₀ unit_pos, two_mul, exp_add, Nat.cast_mul]
    exact (mul_le_mul h h (Nat.cast_nonneg _) (by have := unit_pos; positivity)).trans_eq (by ring)
theorem expLo_le (x : ℚ) : expLo x ≤ exp x * unit := by
  rw [expLo, forceN_eq]
  have := squared_le 32 ⌊(1 + x / 2 ^ 32) * unit⌋.toNat (x / 2 ^ 32) ?_
  · rwa [mul_div_cancel₀ _ (by positivity)] at this
  rcases le_total ⌊(1 + x / 2 ^ 32) * unit⌋ 0 with h | h
  · rw [Int.toNat_eq_zero.2 h, Nat.cast_zero]; have := unit_pos; positivity
  · have h1 : ((⌊(1 + x / 2 ^ 32) * unit⌋.toNat : ℤ) : ℚ) ≤ (1 + x / 2 ^ 32) * unit := by
      rw [Int.toNat_of_nonneg h]; exact Int.floor_le _
    have h2 : (⌊(1 + x / 2 ^ 32) * unit⌋.toNat : ℝ) ≤ (1 + x / 2 ^ 32) * unit := by exact_mod_cast h1
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((x : ℝ) / 2 ^ 32)]) unit_pos.le)

/-- A mixture, by its pairs of a weight and an exponent. -/
abbrev Mix := List (ℚ × ℚ)
/-- Its value at `g`. -/
noncomputable def Mix.at (h : Mix) (g : ℝ) : ℝ := (h.map fun p => p.1 * exp (p.2 * g)).sum

/-- The value and the slope at the midpoint, summed over the terms. -/
def sums (x r y e : ℚ) : Mix → ℚ → ℚ → Bool
  | [], a, b => decide (unit ≤ a - b ∧ unit ≤ a + b)
  | p :: h, a, b => decide (0 ≤ p.1) && forceQ (p.1 * expLo (p.2 * x - y)) fun w => forceQ (a + w) fun a' =>
      forceQ (b + w * (p.2 * r - e)) fun b' => sums x r y e h a' b'
/-- The test on the interval from `x₀` to `x₁`, for the line through `(x₀, y₀)` and `(x₁, y₁)`. -/
def cell (h : Mix) (x₀ y₀ x₁ y₁ : ℚ) : Bool :=
  forceQ ((x₀ + x₁) / 2) fun x => forceQ ((x₁ - x₀) / 2) fun r => forceQ ((y₀ + y₁) / 2) fun y => forceQ ((y₁ - y₀) / 2) fun e =>
    sums x r y e h 0 0

theorem sums_sound {x r y e : ℚ} {θ : ℝ} (hθ : |θ| ≤ 1) : ∀ (h : Mix) (a b : ℚ), sums x r y e h a b = true →
    (unit : ℝ) ≤ a + θ * b + unit * (exp (-(y + θ * e)) * h.at (x + θ * r))
  | [], a, b, hs => by
    obtain ⟨h1, h2⟩ := of_decide_eq_true hs
    have h1 : (unit : ℝ) ≤ a - b := by exact_mod_cast h1
    have h2 : (unit : ℝ) ≤ a + b := by exact_mod_cast h2
    obtain ⟨h3, h4⟩ := abs_le.1 hθ
    simp only [Mix.at, List.map_nil, List.sum_nil, mul_zero, add_zero]
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h1), mul_nonneg (by linarith : 0 ≤ 1 + θ) (sub_nonneg.2 h2)]
  | p :: h, a, b, hs => by
    simp only [sums, forceQ_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
    have ih := sums_sound hθ h _ _ hs.2
    have c0 : (0 : ℝ) ≤ p.1 := by exact_mod_cast hs.1
    have l0 := expLo_le (p.2 * x - y)
    have key : (expLo (p.2 * x - y) : ℝ) * (1 + θ * (p.2 * r - e)) ≤ unit * (exp (-(y + θ * e)) * exp (p.2 * (x + θ * r))) := by
      have e1 : exp (-(y + θ * e)) * exp (p.2 * (x + θ * r)) = exp ((p.2 * x - y : ℚ) : ℝ) * exp (θ * (p.2 * r - e)) := by
        rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      rw [e1, ← mul_assoc, mul_comm (unit : ℝ)]
      exact (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (θ * (p.2 * r - e))]) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right l0 (exp_pos _).le)
    have := mul_le_mul_of_nonneg_left key c0
    simp only [Mix.at, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih this ⊢
    linarith

/-- What the test gives, with the point written as a mean of the two ends. -/
theorem cell_sound {h : Mix} {x₀ y₀ x₁ y₁ : ℚ} (hc : cell h x₀ y₀ x₁ y₁ = true) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    exp ((1 - u) * y₀ + u * y₁) ≤ h.at ((1 - u) * x₀ + u * x₁) := by
  simp only [cell, forceQ_eq] at hc
  have := sums_sound (θ := 2 * u - 1) (abs_le.2 ⟨by linarith, by linarith⟩) h 0 0 hc
  push_cast at this
  rw [mul_zero, add_zero, zero_add, le_mul_iff_one_le_right unit_pos, exp_neg, le_inv_mul_iff₀ (exp_pos _), mul_one] at this
  rwa [show (1 - u) * y₀ + u * y₁ = ((y₀ : ℝ) + y₁) / 2 + (2 * u - 1) * ((y₁ - y₀) / 2) by ring,
    show (1 - u) * x₀ + u * x₁ = ((x₀ : ℝ) + x₁) / 2 + (2 * u - 1) * ((x₁ - x₀) / 2) by ring]

/-- The tests along the points `x :: l`, with the values of `F`. -/
def covers (h : Mix) (F : ℚ → ℚ) : ℚ → List ℚ → Bool
  | _, [] => true
  | x, x' :: l => forceQ x' fun x' => cell h x (F x) x' (F x') && covers h F x' l

/-- A convex exponent that lies below `F` at rational points. -/
theorem covers_sound {h : Mix} {F : ℚ → ℚ} {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G) (hF : ∀ x : ℚ, G x ≤ F x) :
    ∀ (l : List ℚ) (x : ℚ), covers h F x l = true → ∀ g : ℝ, x ≤ g → g ≤ l.getLastD x → l ≠ [] → exp (G g) ≤ h.at g
  | [], _, _, _, _, _, hl => absurd rfl hl
  | x' :: l, x, hc, g, h0, h1, _ => by
    simp only [covers, forceQ_eq, Bool.and_eq_true] at hc
    by_cases hx : g ≤ x'
    · obtain ⟨u, u0, u1, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ g = (1 - u) * x + u * x' := by
        rcases eq_or_lt_of_le (h0.trans hx) with e | e
        · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
        · have := sub_pos.2 e
          exact ⟨(g - x) / (x' - x), div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith), by field_simp; ring⟩
      refine (exp_le_exp.2 ?_).trans (cell_sound hc.1 u0 u1)
      refine (hG.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.2 u1) u0 (by ring)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (hF x) (sub_nonneg.2 u1)) (mul_le_mul_of_nonneg_left (hF x') u0)
    · rw [List.getLastD_cons] at h1
      refine covers_sound hG hF l x' hc.2 g (not_le.1 hx).le h1 ?_
      rintro rfl
      exact hx h1
end Common.Spectrum
