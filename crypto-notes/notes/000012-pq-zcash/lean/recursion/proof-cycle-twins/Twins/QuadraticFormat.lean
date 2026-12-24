import Twins.LazyProbability
import Twins.BoundRows
/-! The quadratic form of one proof format. -/
namespace LazyTwins
/-- roots, steps whose trees have even and odd top height, other classes, even and odd heights -/
noncomputable def Bn (t R e o Z b c : ℝ) : ℝ := (R + e + o + Z) ^ 2 / 2 + (b ^ 2 + c ^ 2) / 2 + 2 * b * c +
  2 * t * (min R e * b + min R o * c)
theorem n1 {τ Y b c : ℝ} (ht : 1 ≤ τ) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    b * c - Y * (b + c) + 2 * (τ + 1) * (Y * b / 2) ≤ τ / 4 * (Y + b + c) ^ 2 := by
  have h1 : τ * ((Y + c) * b) ≤ τ * ((Y + b + c) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Y + c - b)]) (by linarith)
  have h2 : 0 ≤ (τ - 1) * (b * c) := mul_nonneg (by linarith) (by positivity)
  have h4 : 0 ≤ Y * c := by positivity
  nlinarith
theorem n2 {τ Y b c : ℝ} (ht : 1 ≤ τ) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    b * c - Y * (b + c) + 2 * (τ + 1) * (Y * (b + c) / 3) ≤ τ / 4 * (Y + b + c) ^ 2 := by
  have h0 : b * c ≤ (b + c) ^ 2 / 4 := by nlinarith [sq_nonneg (b - c)]
  rw [add_assoc]
  have hN : 0 ≤ b + c := by positivity
  generalize b + c = N at *
  have h1 : 0 ≤ (τ - 1) * (Y - N) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (τ - 1) * (Y * N) := mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ Y * N := by positivity
  nlinarith [sq_nonneg Y]
theorem Bn_le {t R e o Z b c : ℝ} (ht : 2 ≤ t) (hR : 0 ≤ R) (he : 0 ≤ e) (ho : 0 ≤ o)
    (hZ : 0 ≤ Z) (hb : 0 ≤ b) (hc : 0 ≤ c) : Bn t R e o Z b c ≤ (t + 1) / 4 * (R + e + o + Z + b + c) ^ 2 := by
  unfold Bn
  have x1 := min_le_left R e; have x2 := min_le_right R e; have x3 := min_le_left R o
  have x4 := min_le_right R o; have x5 := le_min hR he; have x6 := le_min hR ho
  generalize min R e = x at *; generalize min R o = y at *
  obtain ⟨τ, rfl⟩ : ∃ τ, t = τ + 1 := ⟨t - 1, by ring⟩
  have hY : 0 ≤ R + e + o := by positivity
  have a1 : 2 * x + y ≤ R + e + o := by linarith
  have a2 : x + 2 * y ≤ R + e + o := by linarith
  generalize R + e + o = Y at *
  clear x1 x2 x3 x4 hR he ho
  have z : τ / 4 * (Y + b + c) ^ 2 ≤ τ / 4 * (Y + Z + b + c) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith)
  have z2 : 0 ≤ Z * (b + c) := by positivity
  have key : ∀ M, x * b + y * c ≤ M → b * c - Y * (b + c) + 2 * (τ + 1) * M ≤
      τ / 4 * (Y + b + c) ^ 2 → (Y + Z) ^ 2 / 2 + (b ^ 2 + c ^ 2) / 2 + 2 * b * c +
      2 * (τ + 1) * (x * b + y * c) ≤ (τ + 1 + 1) / 4 * (Y + Z + b + c) ^ 2 := fun M m h => by
    have : 2 * (τ + 1) * (x * b + y * c) ≤ 2 * (τ + 1) * M := mul_le_mul_of_nonneg_left m (by linarith)
    linarith
  by_cases c1 : 2 * c ≤ b
  · exact key _ (by linarith [mul_nonneg (sub_nonneg.2 a1) hb, mul_nonneg (sub_nonneg.2 c1) x6])
      (n1 (by linarith) hY hb hc)
  by_cases c2 : 2 * b ≤ c
  · exact key (Y * c / 2) (by linarith [mul_nonneg (sub_nonneg.2 a2) hc, mul_nonneg (sub_nonneg.2 c2) x5])
      (by have := n1 (τ := τ) (by linarith) hY hc hb; linarith)
  · refine key _ ?_ (n2 (by linarith) hY hb hc)
    linarith [mul_nonneg (sub_nonneg.2 a1) (show 0 ≤ 2 * b - c by linarith),
      mul_nonneg (sub_nonneg.2 a2) (show 0 ≤ 2 * c - b by linarith)]
theorem Bn_up {t R e o Z b c r e' o' z : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : 0 ≤ r) (h2 : 0 ≤ e') (h3 : 0 ≤ o') (s : r + e' + o' + z = 1) :
    Bn t R e o Z b c + (R + e + o + Z) ≤ Bn t (r + R) (e' + e) (o' + o) (z + Z) b c := by
  unfold Bn
  have a1 : min R e * b + min R o * c ≤ min (r + R) (e' + e) * b + min (r + R) (o' + o) * c := by
    gcongr <;> linarith
  have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * t by linarith)
  rw [show r + R + (e' + e) + (o' + o) + (z + Z) = R + e + o + Z + 1 by linarith]
  linarith
end LazyTwins
