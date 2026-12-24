import Graupel.Outside.Statement.Claim
import Common.Tools.Renyi
import Common.Tools.Mean
/-! Graupel's bound is concave in its terms -/
noncomputable section
namespace Graupel.Outside.Join
open Classical Common
open scoped ENNReal
variable {α : Type} (p : PMF α)

/-- The bound on extended reals. -/
def shape (n ε : ℝ) (a b m c : ℝ≥0∞) : ℝ≥0∞ := a + b + .ofReal ε + (.ofReal 1.048 * (m + .ofReal (n / 2 ^ 255) +
  (.ofReal (2 ^ (0.1151 : ℝ)) * (.ofReal (2 ^ (0.0001 : ℝ) / keyTestRate) * c) ^ (449 / 450 : ℝ) + .ofReal (2 ^ (-136.6 : ℝ))))) ^
    (4095 / 4096 : ℝ)
theorem rate_nonneg : 0 ≤ keyTestRate := ENNReal.toReal_nonneg
theorem bound_nonneg {n ε a m c : ℝ} (hn : 0 ≤ n) (he : 0 ≤ ε) (ha : 0 ≤ a) (hm : 0 ≤ m) (hc : 0 ≤ c) : 0 ≤ bound n ε a m c := by
  have := rate_nonneg
  unfold bound rejection; positivity
theorem ofReal_bound {n ε a b m c : ℝ} (hn : 0 ≤ n) (he : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hc : 0 ≤ c) :
    ENNReal.ofReal (bound n ε (a + b) m c) = shape n ε (.ofReal a) (.ofReal b) (.ofReal m) (.ofReal c) := by
  have := rate_nonneg
  unfold bound rejection shape
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hm (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (x := _ * c) (by positivity) (by norm_num), ENNReal.ofReal_mul (by positivity)]
theorem mean_shape (n ε : ℝ) (a b m c : α → ℝ≥0∞) :
    mean p (fun x => shape n ε (a x) (b x) (m x) (c x)) ≤ shape n ε (mean p a) (mean p b) (mean p m) (mean p c) := by
  unfold shape
  rw [mean_add, mean_add, mean_add, mean_const]
  refine add_le_add le_rfl ((mean_rpow_le p _ (by norm_num) (by norm_num)).trans (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  rw [mean_mul, mean_add, mean_add, mean_add, mean_const, mean_const, mean_mul]
  gcongr
  exact (mean_rpow_le p _ (by norm_num) (by norm_num)).trans_eq (by rw [mean_mul])
theorem average_nonneg (f : α → ℝ) : 0 ≤ average p f := ENNReal.toReal_nonneg
theorem ofReal_average {f : α → ℝ} {K : ℝ} (h : ∀ x, f x ≤ K) : ENNReal.ofReal (average p f) = mean p fun x => .ofReal (f x) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mean_le p fun x _ => ENNReal.ofReal_le_ofReal (h x)))
theorem average_bound {n ε K : ℝ} {f a b m c : α → ℝ} (hn : 0 ≤ n) (he : 0 ≤ ε) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ K)
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ K) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ K) (hc : ∀ x, 0 ≤ c x ∧ c x ≤ K)
    (h : ∀ x, f x ≤ bound n ε (a x + b x) (m x) (c x)) :
    average p f ≤ bound n ε (average p a + average p b) (average p m) (average p c) := by
  refine ENNReal.toReal_le_of_le_ofReal (bound_nonneg hn he (add_nonneg (average_nonneg ..) (average_nonneg ..))
    (average_nonneg ..) (average_nonneg ..)) ?_
  rw [ofReal_bound hn he (average_nonneg ..) (average_nonneg ..) (average_nonneg ..) (average_nonneg ..),
    ofReal_average p fun x => (ha x).2, ofReal_average p fun x => (hb x).2, ofReal_average p fun x => (hm x).2,
    ofReal_average p fun x => (hc x).2]
  refine le_trans (mean_mono p fun x _ => ?_) (mean_shape p n ε _ _ _ _)
  rw [← ofReal_bound hn he (ha x).1 (hb x).1 (hm x).1 (hc x).1]
  exact ENNReal.ofReal_le_ofReal (h x)
set_option exponentiation.threshold 3000 in
theorem tests_figure : ((2 : ℝ) ^ 64 + 2 ^ 68) / 2 ^ 256 ≤ 2 ^ (-187.9 : ℝ) := by
  have e : (2 : ℝ) ^ (-187.9 : ℝ) = 2 ^ (0.1 : ℝ) / 2 ^ 188 := by
    rw [show (-187.9 : ℝ) = 0.1 - (188 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
  have l : (17 / 16 : ℝ) ≤ 2 ^ (0.1 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.1 : ℝ)), ← Real.rpow_mul two_pos.le]
    norm_num
  rw [e, le_div_iff₀ (by positivity)]
  exact le_trans (by norm_num) l
end Graupel.Outside.Join
