import Glaze.Game.Proof.Fixed.SeriesPlan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Chebyshev series with integer coefficients, and Clenshaw's rule in integers -/
noncomputable section
namespace Glaze.Game.Fixed
open Real Finset Polynomial.Chebyshev

/-- The Chebyshev polynomial `T_n` at `x`. -/
def cheb (n : ℤ) (x : ℝ) : ℝ := (T ℝ n).eval x
/-- `∑ c_k T_(n+k)(x)`. -/
def seriesFrom (x : ℝ) : ℤ → List ℤ → ℝ
  | _, [] => 0
  | n, a :: c => a * cheb n x + seriesFrom x (n + 1) c
/-- `∑ c_k T_k(x)`. -/
def series (c : List ℤ) (x : ℝ) : ℝ := seriesFrom x 0 c

variable {x M : ℝ}

@[simp] theorem cheb_zero : cheb 0 x = 1 := by simp [cheb]
@[simp] theorem cheb_one : cheb 1 x = x := by simp [cheb]
theorem cheb_neg_one : cheb (-1) x = x := by simp [cheb]
theorem cheb_add_one (n : ℤ) : cheb (n + 1) x = 2 * x * cheb n x - cheb (n - 1) x := by simp [cheb, T_add_one]
theorem abs_cheb_le_one (h : |x| ≤ 1) (n : ℤ) : |cheb n x| ≤ 1 := abs_eval_T_real_le_one n h

/-- A little outside `[-1, 1]`. -/
theorem abs_cheb_le_exp {ε : ℝ} (ε0 : 0 ≤ ε) (h : |x| ≤ 1 + ε) (n : ℤ) : |cheb n x| ≤ exp (n ^ 2 * ε) := by
  rcases le_total |x| 1 with c | c
  · exact (abs_cheb_le_one c n).trans (one_le_exp (by positivity))
  have e : |cheb n x| = |cheb n (|x|)| := by
    rcases abs_choice x with s | s
    · rw [s]
    · rw [s, cheb, cheb, T_eval_neg, abs_mul]
      rcases Int.units_eq_one_or n.negOnePow with u | u <;> simp [u]
  obtain ⟨θ, θ0, hθ⟩ : ∃ θ, 0 ≤ θ ∧ cosh θ = |x| := ⟨_, arcosh_nonneg c, cosh_arcosh c⟩
  have s : θ / 2 ≤ sinh (θ / 2) := self_le_sinh_iff.2 (by linarith)
  have d := cosh_two_mul (θ / 2)
  rw [cosh_sq, show 2 * (θ / 2) = θ by ring] at d
  rw [e, ← hθ, cheb, T_real_cosh, abs_of_pos (cosh_pos _)]
  refine (cosh_le_exp_half_sq _).trans (exp_le_exp.2 ?_)
  rw [mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem seriesFrom_eq_sum : ∀ (c : List ℤ) (n : ℤ), seriesFrom x n c = ∑ k ∈ range c.length, c.getD k 0 * cheb (n + k) x
  | [], _ => by simp [seriesFrom]
  | a :: c, n => by
    rw [seriesFrom, seriesFrom_eq_sum c, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_zero, add_zero, Nat.cast_succ, add_assoc, add_comm (1 : ℤ)]
theorem series_eq_sum (c : List ℤ) : series c x = ∑ k ∈ range c.length, c.getD k 0 * cheb k x := by
  simp only [series, seriesFrom_eq_sum, zero_add]

theorem floor_near (a : ℤ) (s : ℕ) : |((a / 2 ^ s : ℤ) : ℝ) - a / 2 ^ s| ≤ 1 := by
  have p : (0 : ℤ) < 2 ^ s := by positivity
  have h1 : ((a / 2 ^ s : ℤ) : ℝ) * 2 ^ s ≤ a := by exact_mod_cast Int.ediv_mul_le a p.ne'
  have h2 : (a : ℝ) ≤ ((a / 2 ^ s : ℤ) + 1) * 2 ^ s := by exact_mod_cast (Int.lt_ediv_add_one_mul_self a p).le
  rw [← le_div_iff₀ (by positivity)] at h1
  rw [← div_le_iff₀ (by positivity)] at h2
  rw [abs_le]; constructor <;> linarith

theorem fold_near (t : ℤ) (M0 : 0 ≤ M) : ∀ (c : List ℤ) (n : ℕ), (∀ k < n + c.length, |cheb k (t / 2 ^ 112)| ≤ M) →
    let b := c.foldr (fun x (b : ℤ × ℤ) => (x + 2 * t * b.1 / 2 ^ 112 - b.2, b.1)) (0, 0)
    |b.1 * cheb n (t / 2 ^ 112) - b.2 * cheb (n - 1) (t / 2 ^ 112) - seriesFrom (t / 2 ^ 112) n c| ≤ c.length * M
  | [], n, _ => by simp [seriesFrom]
  | a :: c, n, h => by
    have ih := fold_near t M0 c (n + 1) fun k hk => h k (by rw [List.length_cons]; omega)
    have hn := h n (by simp)
    simp only [List.foldr_cons, seriesFrom, List.length_cons] at ih ⊢
    generalize c.foldr _ _ = b at ih ⊢
    have f := floor_near (2 * t * b.1) 112
    have g := mul_le_mul f hn (abs_nonneg _) zero_le_one
    push_cast at ih f g ⊢
    rw [add_sub_cancel_right, cheb_add_one] at ih
    rw [← abs_mul] at g
    refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans ((add_le_add ih g).trans_eq (by ring)))
    ring

/-- Each rounding acts as an error of at most one in a coefficient. -/
theorem chebyshev_near_of (c : List ℤ) (t : ℤ) (h : ∀ k < c.length, |cheb k (t / 2 ^ 112)| ≤ M) :
    |Spec.chebyshev c t - series c (t / 2 ^ 112)| ≤ c.length * M := by
  rcases c with _ | ⟨a, c⟩
  · simp [Spec.chebyshev, series, seriesFrom]
  have M1 : 1 ≤ M := by simpa using h 0 (by simp)
  have ih := fold_near t (by linarith) c 1 fun k hk => h k (by rw [List.length_cons]; omega)
  simp only [Spec.chebyshev, series, seriesFrom, List.tail_cons, List.headD_cons, List.length_cons] at ih ⊢
  generalize c.foldr _ _ = b at ih ⊢
  have f := floor_near (t * b.1) 112
  push_cast at ih f ⊢
  rw [cheb_zero, cheb_one] at ih
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans ((add_le_add ih f).trans (by linarith)))
  rw [cheb_zero]; ring

theorem chebyshev_near (c : List ℤ) {t : ℤ} (h : |(t : ℝ) / 2 ^ 112| ≤ 1) :
    |Spec.chebyshev c t - series c (t / 2 ^ 112)| ≤ c.length :=
  (chebyshev_near_of c t fun k _ => abs_cheb_le_one h k).trans_eq (mul_one _)

theorem chebyshev_near_exp (c : List ℤ) {t : ℤ} {ε : ℝ} (ε0 : 0 ≤ ε) (h : |(t : ℝ) / 2 ^ 112| ≤ 1 + ε) :
    |Spec.chebyshev c t - series c (t / 2 ^ 112)| ≤ c.length * exp (c.length ^ 2 * ε) :=
  chebyshev_near_of c t fun k hk => (abs_cheb_le_exp ε0 h k).trans (exp_le_exp.2 (by
    have : (k : ℝ) ≤ c.length := by exact_mod_cast hk.le
    push_cast; gcongr))

/-! ## Sums, multiples and powers in the basis -/

def plus : List ℤ → List ℤ → List ℤ
  | [], d => d
  | c, [] => c
  | a :: c, b :: d => (a + b) :: plus c d
def times (a : ℤ) (c : List ℤ) : List ℤ := c.map (a * ·)
/-- The product with `2x`. -/
def twice (c : List ℤ) : List ℤ := plus (0 :: c) (plus [0, c.headD 0] c.tail)
/-- The polynomial `∑ p_k (α 2x + β)^k`. -/
def ofPowers (α β : ℤ) (p : List ℤ) : List ℤ := p.foldr (fun a r => plus [a] (plus (times α (twice r)) (times β r))) []
/-- The sum of the sizes of the coefficients. -/
def weight (c : List ℤ) : ℤ := (c.map (|·|)).sum

theorem seriesFrom_plus : ∀ (c d : List ℤ) (n : ℤ), seriesFrom x n (plus c d) = seriesFrom x n c + seriesFrom x n d
  | [], d, _ => by simp [plus, seriesFrom]
  | _ :: _, [], _ => by simp [plus, seriesFrom]
  | a :: c, b :: d, n => by simp only [plus, seriesFrom, seriesFrom_plus c d, Int.cast_add]; ring
theorem seriesFrom_times (a : ℤ) : ∀ (c : List ℤ) (n : ℤ), seriesFrom x n (times a c) = a * seriesFrom x n c
  | [], _ => by simp [times, seriesFrom]
  | b :: c, n => by
    have := seriesFrom_times a c (n + 1)
    simp only [times, List.map_cons, seriesFrom, Int.cast_mul] at this ⊢
    rw [this]; ring
theorem seriesFrom_shift : ∀ (c : List ℤ) (n : ℤ), 2 * x * seriesFrom x n c = seriesFrom x (n + 1) c + seriesFrom x (n - 1) c
  | [], _ => by simp [seriesFrom]
  | a :: c, n => by
    simp only [seriesFrom, mul_add, seriesFrom_shift c, cheb_add_one n, add_sub_cancel_right, sub_add_cancel]; ring

theorem series_plus (c d : List ℤ) : series (plus c d) x = series c x + series d x := seriesFrom_plus c d 0
theorem series_times (a : ℤ) (c : List ℤ) : series (times a c) x = a * series c x := seriesFrom_times a c 0
theorem series_single (a : ℤ) : series [a] x = a := by simp [series, seriesFrom]
theorem series_twice (c : List ℤ) : series (twice c) x = 2 * x * series c x := by
  rw [twice, series_plus, series_plus, series, series, series, series, seriesFrom_shift]
  cases c <;> simp [seriesFrom, cheb_neg_one]
theorem series_ofPowers (α β : ℤ) : ∀ p : List ℤ,
    series (ofPowers α β p) x = ∑ k ∈ range p.length, p.getD k 0 * (α * (2 * x) + β) ^ k
  | [] => by simp [ofPowers, series, seriesFrom]
  | a :: p => by
    rw [ofPowers, List.foldr_cons, ← ofPowers, series_plus, series_single, series_plus, series_times, series_times, series_twice,
      series_ofPowers α β p, List.length_cons, sum_range_succ', ← mul_assoc, ← add_mul, mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    exact congrArg (· + _) (sum_congr rfl fun k _ => by ring)
theorem series_ofPowers_range (α β : ℤ) (g : ℕ → ℤ) (n : ℕ) :
    series (ofPowers α β ((List.range n).map g)) x = ∑ k ∈ range n, g k * (α * (2 * x) + β) ^ k := by
  rw [series_ofPowers, List.length_map, List.length_range]
  exact sum_congr rfl fun k hk => by rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem abs_seriesFrom_le : ∀ (c : List ℤ) (n : ℕ), (∀ k < n + c.length, |cheb k x| ≤ M) → |seriesFrom x n c| ≤ weight c * M
  | [], _, _ => by simp [seriesFrom, weight]
  | a :: c, n, h => by
    have ih := abs_seriesFrom_le c (n + 1) fun k hk => h k (by rw [List.length_cons]; omega)
    have hn := mul_le_mul_of_nonneg_left (h n (by simp)) (abs_nonneg (a : ℝ))
    simp only [seriesFrom, weight, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs, Nat.cast_succ] at ih ⊢
    rw [← abs_mul] at hn
    exact (abs_add_le _ _).trans (by linarith)
theorem abs_series_le_of (c : List ℤ) (h : ∀ k < c.length, |cheb k x| ≤ M) : |series c x| ≤ weight c * M :=
  abs_seriesFrom_le c 0 fun k hk => h k (by omega)
theorem abs_series_le (c : List ℤ) (h : |x| ≤ 1) : |series c x| ≤ weight c :=
  (abs_series_le_of c fun k _ => abs_cheb_le_one h k).trans_eq (mul_one _)
/-- Two series lie near each other if their coefficients do. -/
theorem series_near (c d : List ℤ) (K L : ℤ) {B : ℤ} (hB : weight (plus (times K c) (times (-L) d)) ≤ B) (h : |x| ≤ 1) :
    |K * series c x - L * series d x| ≤ B := by
  have := (abs_series_le _ h).trans (Int.cast_le.2 hB)
  rwa [series_plus, series_times, series_times, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this

end Glaze.Game.Fixed
