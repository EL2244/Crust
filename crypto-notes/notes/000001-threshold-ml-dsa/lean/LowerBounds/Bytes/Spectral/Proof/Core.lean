import Common.Tools.Law
import Common.Tools.Prog
import LowerBounds.Bytes.Spectral.Statement
/-! # The walk on a small set

For a function `φ ≥ 0` let `R d` be its autocorrelation. The numbers `n k`, the means of `R` at a difference of two sums of
`k` steps, are squared norms of `P^k φ`. Cauchy-Schwarz makes them log-convex. -/
noncomputable section
namespace LowerBounds.Bytes.Spectral
open Common Classical Finset
open scoped ENNReal
variable {α M G : Type} [AddCommGroup M] [AddCommGroup G]

theorem two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to NNReal using ha; lift b to NNReal using hb
  have : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by rw [← mul_assoc]; exact two_mul_le_add_sq a b
  exact_mod_cast this

theorem cauchy (w f g : α → ℝ≥0∞) : (∑' x, w x * (f x * g x)) ^ 2 ≤ (∑' x, w x * f x ^ 2) * ∑' x, w x * g x ^ 2 := by
  have e : ∀ a b : α → ℝ≥0∞, (∑' x, a x) * ∑' y, b y = ∑' x, ∑' y, a x * b y := fun a b => by
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [sq, e, two_mul (_ * _), e]
  nth_rewrite 2 [ENNReal.tsum_comm]
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
  calc _ = w x * w y * (2 * (f x * g y * (f y * g x))) := by ring
    _ ≤ w x * w y * ((f x * g y) ^ 2 + (f y * g x) ^ 2) := mul_le_mul_right (two_mul_le _ _) _
    _ = _ := by ring
theorem cauchy' (f g : α → ℝ≥0∞) : (∑' x, f x * g x) ^ 2 ≤ (∑' x, f x ^ 2) * ∑' x, g x ^ 2 := by
  simpa using cauchy (fun _ => 1) f g
theorem mean_tsum {β : Type} (p : PMF α) (f : α → β → ℝ≥0∞) : mean p (fun a => ∑' y, f a y) = ∑' y, mean p (f · y) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem tsum_shift (f : G → ℝ≥0∞) (d : G) : ∑' y, f (y + d) = ∑' y, f y := (Equiv.addRight d).tsum_eq f

/-- The distribution of the sum of two independent draws. -/
def cv (p q : PMF G) : PMF G := p.bind fun a => q.map (a + ·)
theorem mean_cv (p q : PMF G) (g : G → ℝ≥0∞) : mean (cv p q) g = mean p fun a => mean q fun b => g (a + b) := by
  simp only [cv, mean_bind, mean_map]
/-- Distributions on a group under convolution. -/
@[reducible] def conv : CommMonoid (PMF G) where
  mul := cv
  one := PMF.pure 0
  mul_assoc p q r := ext_mean fun g => by
    show mean (cv (cv p q) r) g = mean (cv p (cv q r)) g
    simp only [mean_cv, add_assoc]
  one_mul p := ext_mean fun g => by show mean (cv (.pure 0) p) g = _; simp only [mean_cv, mean_pure, zero_add]
  mul_one p := ext_mean fun g => by show mean (cv p (.pure 0)) g = _; simp only [mean_cv, mean_pure, add_zero]
  mul_comm p q := ext_mean fun g => by
    show mean (cv p q) g = mean (cv q p) g
    rw [mean_cv, mean_cv, mean_comm]; simp only [add_comm]
attribute [local instance] conv
theorem mean_conv (p q : PMF G) (g : G → ℝ≥0∞) : mean (p * q) g = mean p fun a => mean q fun b => g (a + b) :=
  mean_cv p q g
theorem mean_one (g : G → ℝ≥0∞) : mean 1 g = g 0 := mean_pure _ _
/-- The image under an additive map. -/
def push (c : M →+ G) : PMF M →* PMF G where
  toFun p := PMF.map c p
  map_one' := ext_mean fun g => by rw [mean_map, mean_one, mean_one, map_zero]
  map_mul' p q := ext_mean fun g => by simp only [mean_conv, mean_map, map_add]
theorem mean_push (c : M →+ G) (p : PMF M) (g : G → ℝ≥0∞) : mean (push c p) g = mean p fun a => g (c a) := mean_map ..
/-- The reflection. -/
def bar : PMF G →* PMF G := push (negAddMonoidHom)
theorem mean_bar (p : PMF G) (g : G → ℝ≥0∞) : mean (bar p) g = mean p fun a => g (-a) := mean_map ..
theorem bar_bar (p : PMF G) : bar (bar p) = p := ext_mean fun g => by simp only [mean_bar, neg_neg]

theorem draws_eq (χ : PMF M) (ν : ℕ) : draws χ ν = χ ^ ν := by
  induction ν with
  | zero => exact ext_mean fun g => by rw [pow_zero, mean_one, draws, mean_map]; exact mean_pure _ _
  | succ ν ih =>
    refine ext_mean fun g => ?_
    rw [pow_succ', mean_conv, ← ih]
    simp only [draws, each_succ, mean_map, mean_bind', mean_pure', Fin.sum_cons]

theorem returns_eq (χ : PMF M) (ν : ℕ) : returns χ ν = ∑' t, draws χ ν t ^ 2 := by
  rw [returns, ← mean_ind, mean_bind]
  have : ∀ a, mean ((draws χ ν).map (a, ·)) (fun x => ind (x.1 = x.2)) = draws χ ν a := fun a => by
    rw [mean_map, ← mean_ind_eq]; exact mean_congr _ fun b _ => ind_congr eq_comm
  simp only [this]
  simp only [mean, sq]

/-- No difference is likelier than zero. -/
theorem diff_le (c : M →+ G) (hc : Function.Injective c) (p : PMF M) (d : G) :
    mean p (fun a => mean p fun b => ind (c a - c b = d)) ≤ ∑' t, p t ^ 2 := by
  by_cases h : ∃ e, c e = d
  · obtain ⟨e, rfl⟩ := h
    have : ∀ a, mean p (fun b => ind (c a - c b = c e)) = p (a + -e) := fun a => by
      rw [← mean_ind_eq]
      exact mean_congr _ fun b _ => ind_congr (by
        rw [← map_sub, hc.eq_iff]; constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel)
    simp only [this]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((cauchy' p fun a => p (a + -e)).trans_eq ?_)
    rw [tsum_shift fun a => p a ^ 2, sq]
  · exact mean_le _ fun a _ => mean_le _ fun b _ => (ind_neg fun e => h ⟨a - b, by rw [map_sub, e]⟩).trans_le zero_le

variable (φ : G → ℝ≥0∞)
def auto (d : G) : ℝ≥0∞ := ∑' y, φ (y + d) * φ y
theorem inner_eq (p q : PMF G) :
    ∑' y, mean p (fun a => φ (y + a)) * mean q (fun b => φ (y + b)) = mean (p * bar q : PMF G) (auto φ) := by
  have e : ∀ y, mean p (fun a => φ (y + a)) * mean q (fun b => φ (y + b)) =
      mean p fun a => mean q fun b => φ (y + a) * φ (y + b) := fun y => by simp only [mean_mul, mean_mul_const]
  rw [mean_conv, tsum_congr e, ← mean_tsum]
  refine mean_congr _ fun a _ => ?_
  rw [← mean_tsum, mean_bar]
  refine mean_congr _ fun b _ => ?_
  rw [auto, ← tsum_shift (fun y => φ (y + (a + -b)) * φ y) b]
  exact tsum_congr fun y => by congr 2; abel
theorem conv_cauchy (p q : PMF G) : mean (p * bar q : PMF G) (auto φ) ^ 2 ≤
    mean (p * bar p : PMF G) (auto φ) * mean (q * bar q : PMF G) (auto φ) := by
  simp only [← inner_eq, ← sq]; exact cauchy' _ _
theorem auto_le (d : G) : auto φ d ≤ ∑' y, φ y ^ 2 :=
  (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((cauchy' _ _).trans_eq (by rw [tsum_shift fun y => φ y ^ 2, sq]))

theorem convex_pow {n : ℕ → ℝ≥0∞} (fin : ∀ k, n k ≠ ⊤) (h : ∀ k, n (k + 1) ^ 2 ≤ n k * n (k + 2)) (k : ℕ) :
    n 1 ^ (k + 1) ≤ n 0 ^ k * n (k + 1) := by
  have step : ∀ k, n 1 * n k ≤ n 0 * n (k + 1) := fun k => by
    induction k with
    | zero => exact (mul_comm _ _).le
    | succ k ih =>
      rcases eq_or_ne (n (k + 1)) 0 with e | e
      · simp [e]
      have e' : n k ≠ 0 := fun e' => e (by simpa [e'] using h k)
      refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero e' e) (ENNReal.mul_ne_top (fin _) (fin _))).1 ?_
      calc _ = n 1 * n k * n (k + 1) ^ 2 := by ring
        _ ≤ n 0 * n (k + 1) * (n k * n (k + 2)) := mul_le_mul' ih (h k)
        _ = _ := by ring
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ = n 1 * n 1 ^ (k + 1) := by ring
      _ ≤ n 0 ^ k * (n 1 * n (k + 1)) := (mul_le_mul_right ih _).trans_eq (by ring)
      _ ≤ n 0 ^ k * (n 0 * n (k + 2)) := mul_le_mul_right (step _) _
      _ = _ := by ring

/-- The norm of one step on a function with small support. -/
theorem step_norm (χ : PMF M) (c : M →+ G) (hc : Function.Injective c) (O : Finset G) (hO : ∀ z ∉ O, φ z = 0)
    (fin : ∑' y, φ y ^ 2 ≠ ⊤) (k : ℕ) :
    (∑' y, mean χ (fun u => φ (y + c u)) ^ 2) ^ (k + 1) ≤ #O * returns χ (k + 1) * (∑' y, φ y ^ 2) ^ (k + 1) := by
  let x : PMF G := push c χ
  let n : ℕ → ℝ≥0∞ := fun k => mean ((x * bar x) ^ k : PMF G) (auto φ)
  have n0 : n 0 = ∑' y, φ y ^ 2 := by simp only [n, pow_zero, mean_one, auto, add_zero, sq]
  have n1 : n 1 = ∑' y, mean χ (fun u => φ (y + c u)) ^ 2 := by
    simp only [n, pow_one, ← inner_eq, sq, x, mean_push]
  have h := convex_pow (n := n) (fun k => ne_top_of_le_ne_top fin (mean_le _ fun d _ => auto_le φ d)) (fun k => by
    have := conv_cauchy φ (x ^ k) (bar x * x ^ (k + 1))
    simp only [map_mul, map_pow, bar_bar] at this
    have e1 : x ^ k * (x * bar x ^ (k + 1)) = (x * bar x) ^ (k + 1) := by rw [mul_pow, pow_succ x, mul_assoc]
    have e2 : bar x * x ^ (k + 1) * (x * bar x ^ (k + 1)) = (x * bar x) ^ (k + 2) := by
      rw [mul_pow, pow_succ x (k + 1), pow_succ' (bar x) (k + 1)]; ac_rfl
    rwa [e1, e2, ← mul_pow] at this) k
  have l1 : (∑' y, φ y) ^ 2 ≤ #O * ∑' y, φ y ^ 2 := by
    have := cauchy' (fun y => if y ∈ O then 1 else 0) φ
    have e1 : ∑' y, (if y ∈ O then 1 else 0) * φ y = ∑' y, φ y := tsum_congr fun y => by
      by_cases e : y ∈ O <;> simp [e, hO]
    have e2 : ∑' y, (if y ∈ O then (1 : ℝ≥0∞) else 0) ^ 2 = #O := by
      rw [tsum_eq_sum (s := O) fun y e => by simp [e]]; simp +contextual [sum_congr rfl fun y (e : y ∈ O) => if_pos e]
    rwa [e1, e2] at this
  have top : n (k + 1) ≤ returns χ (k + 1) * (∑' y, φ y) ^ 2 := by
    have e : ∀ d, auto φ d = ∑' y, ∑' z, ind (d = z - y) * (φ z * φ y) := fun d => tsum_congr fun y => by
      rw [tsum_eq_single (y + d) fun z hz => by rw [ind_neg fun e => hz (by rw [e]; abel), zero_mul], ind_pos (by abel), one_mul]
    have m : n (k + 1) = ∑' y, ∑' z, mean ((x * bar x) ^ (k + 1)) (fun d => ind (d = z - y)) * (φ z * φ y) := by
      simp only [n, funext e, mean_tsum, mean_mul_const]
    have s : returns χ (k + 1) * (∑' y, φ y) ^ 2 = ∑' y, ∑' z, returns χ (k + 1) * (φ z * φ y) := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sq]
    rw [m, s]
    refine ENNReal.tsum_le_tsum fun y => ENNReal.tsum_le_tsum fun z => mul_le_mul_left ?_ _
    simp only [mul_pow, ← map_pow, x, ← draws_eq, mean_conv, mean_bar, mean_push]
    rw [returns_eq]; simpa only [sub_eq_add_neg] using diff_le c hc (draws χ (k + 1)) (z - y)
  rw [n0, n1] at h
  calc _ ≤ _ := h
    _ ≤ (∑' y, φ y ^ 2) ^ k * (returns χ (k + 1) * (#O * ∑' y, φ y ^ 2)) :=
      mul_le_mul_right (top.trans (mul_le_mul_right l1 _)) _
    _ = _ := by ring

theorem sq_root (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

omit φ in
theorem core : Core := fun M G _ _ χ c μ F S O ν hc hF hS hν => by
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  let φ : G → ℝ≥0∞ := fun z => if z ∈ O then S z ^ (1 / 2 : ℝ) else 0
  have n0 : ∑' y, φ y ^ 2 = ∑ z ∈ O, S z := by
    rw [tsum_eq_sum (s := O) fun y e => by simp [φ, e]]
    exact sum_congr rfl fun z e => by simp only [φ, if_pos e, sq_root]
  have h := step_norm φ χ c hc O (fun z e => if_neg e) (by rw [n0]; exact ENNReal.sum_ne_top.2 fun z _ => hS z) k
  rw [n0] at h
  rw [pow_mul]
  refine le_trans (ENNReal.pow_le_pow_left ?_) h
  have c2 := cauchy' (fun y => mean χ fun u => φ (y + c u)) fun y => μ y ^ (1 / 2 : ℝ)
  simp only [sq_root, PMF.tsum_coe, mul_one, ← mean_mul_const, ← mean_tsum] at c2
  refine le_trans (ENNReal.pow_le_pow_left (mean_mono _ fun u _ => ?_)) c2
  rw [← tsum_shift _ (-c u)]
  refine (sum_le_sum fun z e => ?_).trans (ENNReal.sum_le_tsum O)
  simp only [neg_add_cancel_right, φ, if_pos e]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, sq_root, sq_root, sq, ← sub_eq_add_neg]
  exact mul_le_mul' (min_le_right _ _) ((min_le_left _ _).trans (hF u z))

end LowerBounds.Bytes.Spectral
