import Refine.Glaze.Proof.Normal.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
/-! # Series in cosines, and polynomials written in them -/
noncomputable section
namespace Refine.Glaze.Tb
open Real

/-- The sum of c_j cos((m + j) θ). -/
def ev (θ : ℝ) : ℝ → List ℤ → ℝ
  | _, [] => 0
  | m, x :: c => x * cos (m * θ) + ev θ (m + 1) c
def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: add a b
def scale (k : ℤ) (c : List ℤ) : List ℤ := c.map (k * ·)
def size (c : List ℤ) : ℤ := (c.map (|·|)).sum
/-- The product with 2 cos θ. -/
def twice : List ℤ → List ℤ
  | [] => []
  | x :: c => add (0 :: x :: c) (add [0, x] c)
/-- The polynomial with coefficients a, lowest first, at α 2 cos θ + β. -/
def horner (α β : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => let h := horner α β a; add [x] (add (scale α (twice h)) (scale β h))
def poly (w : ℝ) : List ℤ → ℝ
  | [] => 0
  | x :: a => x + w * poly w a

variable (θ : ℝ)
theorem ev_add (a b : List ℤ) (m : ℝ) : ev θ m (add a b) = ev θ m a + ev θ m b := by
  induction a generalizing b m with
  | nil => simp [add, ev]
  | cons x a ih => cases b with
    | nil => simp [add, ev]
    | cons y b => simp only [add, ev, ih]; push_cast; ring
theorem ev_scale (k : ℤ) (c : List ℤ) (m : ℝ) : ev θ m (scale k c) = k * ev θ m c := by
  induction c generalizing m with
  | nil => simp [scale, ev]
  | cons x c ih =>
    have := ih (m + 1)
    simp only [scale, List.map_cons, ev] at this ⊢
    rw [this]; push_cast; ring
theorem ev_le (c : List ℤ) (m : ℝ) : |ev θ m c| ≤ size c := by
  induction c generalizing m with
  | nil => simp [size, ev]
  | cons x c ih =>
    have h : |(x : ℝ) * cos (m * θ)| ≤ |(x : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have := ih (m + 1)
    simp only [size, List.map_cons, List.sum_cons, ev] at this ⊢
    rw [Int.cast_add, Int.cast_abs]
    exact (abs_add_le _ _).trans (add_le_add h this)
theorem cos_step (m : ℝ) : 2 * cos θ * cos (m * θ) = cos ((m + 1) * θ) + cos ((m - 1) * θ) := by
  rw [add_mul, sub_mul, one_mul, cos_add, cos_sub]; ring
theorem ev_step (c : List ℤ) (m : ℝ) : 2 * cos θ * ev θ m c = ev θ (m + 1) c + ev θ (m - 1) c := by
  induction c generalizing m with
  | nil => simp [ev]
  | cons x c ih =>
    have := ih (m + 1)
    simp only [ev]
    rw [show m - 1 + 1 = m + 1 - 1 by ring]
    linear_combination this + x * cos_step θ m
theorem ev_twice (c : List ℤ) : ev θ 0 (twice c) = 2 * cos θ * ev θ 0 c := by
  cases c with
  | nil => simp [twice, ev]
  | cons x c =>
    rw [ev_step, twice, ev_add, ev_add]
    simp [ev]
theorem ev_horner (α β : ℤ) (a : List ℤ) : ev θ 0 (horner α β a) = poly (α * (2 * cos θ) + β) a := by
  induction a with
  | nil => simp [horner, ev, poly]
  | cons x a ih => simp only [horner, ev_add, ev_scale, ev_twice, ih, poly, ev]; simp; ring
theorem poly_range (w : ℝ) (g : ℕ → ℤ) (n : ℕ) : poly w ((List.range n).map g) = ∑ m ∈ Finset.range n, g m * w ^ m := by
  induction n generalizing g with
  | zero => simp [poly]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, poly, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp, pow_zero, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring

/-- One rounding of the program. -/
theorem floor_near (x : ℤ) : |((x / 2 ^ 112 : ℤ) : ℝ) - x / 2 ^ 112| ≤ 1 := by
  have a := Int.mul_ediv_add_emod x (2 ^ 112)
  have b := Int.emod_nonneg x (show (2 ^ 112 : ℤ) ≠ 0 by positivity)
  have c := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 ^ 112 by positivity)
  generalize x / 2 ^ 112 = u at *
  generalize x % 2 ^ 112 = r at *
  have a' : (x : ℝ) = 2 ^ 112 * u + r := by exact_mod_cast a.symm
  have b' : (0 : ℝ) ≤ r := by exact_mod_cast b
  have c' : (r : ℝ) < 2 ^ 112 := by exact_mod_cast c
  rw [a', abs_le, add_div, mul_div_cancel_left₀ _ (by positivity)]
  have : (r : ℝ) / 2 ^ 112 ≤ 1 := by rw [div_le_one (by positivity)]; exact c'.le
  have : (0 : ℝ) ≤ r / 2 ^ 112 := by positivity
  constructor <;> linarith
theorem terms_near {t : ℤ} (h : cos θ = t / 2 ^ 112) (c : List ℤ) (m : ℝ) :
    |(Nm.terms c t).1 * cos (m * θ) - (Nm.terms c t).2 * cos ((m - 1) * θ) - ev θ m c| ≤ c.length := by
  induction c generalizing m with
  | nil => simp [Nm.terms, ev]
  | cons x c ih =>
    have i := ih (m + 1)
    have f := floor_near (2 * t * (Nm.terms c t).1)
    show |((x + 2 * t * (Nm.terms c t).1 / 2 ^ 112 - (Nm.terms c t).2 : ℤ) : ℝ) * cos (m * θ) -
      ((Nm.terms c t).1 : ℝ) * cos ((m - 1) * θ) - (x * cos (m * θ) + ev θ (m + 1) c)| ≤ _
    generalize 2 * t * (Nm.terms c t).1 / 2 ^ 112 = u at f ⊢
    generalize (Nm.terms c t).1 = b₁ at *
    generalize (Nm.terms c t).2 = b₂ at *
    have s := cos_step θ m
    have k : |((u : ℝ) - ((2 * t * b₁ : ℤ) : ℝ) / 2 ^ 112) * cos (m * θ)| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ f (abs_nonneg _) (abs_cos_le_one _)
    rw [show m + 1 - 1 = m by ring] at i
    have e : ((x + u - b₂ : ℤ) : ℝ) * cos (m * θ) - b₁ * cos ((m - 1) * θ) - (x * cos (m * θ) + ev θ (m + 1) c) =
        ((u : ℝ) - ((2 * t * b₁ : ℤ) : ℝ) / 2 ^ 112) * cos (m * θ) +
          (b₁ * cos ((m + 1) * θ) - b₂ * cos (m * θ) - ev θ (m + 1) c) := by
      push_cast; rw [h] at s; linear_combination b₁ * s
    rw [e, List.length_cons, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith)
/-- The program gives the series in cosines, up to one unit for each term. -/
theorem chebyshev_near {t : ℤ} (h : cos θ = t / 2 ^ 112) (c : List ℤ) : |(Normal.chebyshev c t : ℝ) - ev θ 0 c| ≤ c.length := by
  cases c with
  | nil => simp [Normal.chebyshev, ev]
  | cons x c =>
    have i := terms_near θ h c 1
    have f := floor_near (t * (Nm.terms c t).1)
    show |((x + t * (Nm.terms c t).1 / 2 ^ 112 - (Nm.terms c t).2 : ℤ) : ℝ) - (x * cos (0 * θ) + ev θ (0 + 1) c)| ≤ _
    generalize t * (Nm.terms c t).1 / 2 ^ 112 = u at f ⊢
    simp only [one_mul, sub_self, zero_mul, cos_zero, mul_one, zero_add, h, List.length_cons] at i ⊢
    push_cast at f ⊢
    have := abs_le.1 i; have := abs_le.1 f
    rw [abs_le]; constructor <;> nlinarith
theorem angle {t : ℤ} (h : |t| ≤ 2 ^ 112) : cos (arccos (t / 2 ^ 112)) = t / 2 ^ 112 := by
  have : |(t : ℝ)| ≤ 2 ^ 112 := by exact_mod_cast h
  have := abs_le.1 this
  exact cos_arccos (by rw [le_div_iff₀ (by positivity)]; linarith) (by rw [div_le_one (by positivity)]; linarith)
/-- K times a series lies near L times a polynomial, if the coefficients in cosines do. -/
theorem near_poly (c a : List ℤ) (K L α β B : ℤ) (h : size (add (scale K c) (scale (-L) (horner α β a))) ≤ B) :
    |K * ev θ 0 c - L * poly (α * (2 * cos θ) + β) a| ≤ B := by
  have := (ev_le θ _ 0).trans (Int.cast_le.2 h)
  rw [ev_add, ev_scale, ev_scale, ev_horner] at this
  simpa [sub_eq_add_neg] using this

end Refine.Glaze.Tb
