import Graupel.Proof.HeadDefs
namespace Graupel.Proof.Head.Theta
open Finset

noncomputable def ev (z : ℂ) : List ℚ → ℂ
  | [] => 0
  | c :: a => c + z * ev z a
def add : List ℚ → List ℚ → List ℚ
  | [], b => b
  | c :: a, [] => c :: a
  | c :: a, d :: b => (c + d) :: add a b
def smul (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | d :: a => (c * d) :: smul c a
def sub (a b : List ℚ) : List ℚ := add a (smul (-1) b)
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: a, b => add (smul c b) (0 :: mul a b)
def sum (f : ℕ → List ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => add (sum f n) (f n)
def size (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: a => |c| + R * size R a
def lip (R : ℚ) : List ℚ → ℚ
  | [] => 0
  | _ :: a => size R a + R * lip R a
def data (cs : List ℤ) : List ℚ :=
  [co cs 0, co cs 1, co cs 2, co cs 3, co cs 4, co cs 5, co cs 6, co cs 7, co cs 8, co cs 9, co cs 10]

variable {z : ℂ}

theorem ev_add : ∀ a b : List ℚ, ev z (add a b) = ev z a + ev z b
  | [], b => by simp [add, ev]
  | c :: a, [] => by simp [add, ev]
  | c :: a, d :: b => by simp only [add, ev, ev_add a b]; push_cast; ring

theorem ev_smul (c : ℚ) : ∀ a : List ℚ, ev z (smul c a) = c * ev z a
  | [] => by simp [smul, ev]
  | d :: a => by simp only [smul, ev, ev_smul c a]; push_cast; ring

theorem ev_sub (a b : List ℚ) : ev z (sub a b) = ev z a - ev z b := by
  simp only [sub, ev_add, ev_smul]; push_cast; ring

theorem ev_mul : ∀ a b : List ℚ, ev z (mul a b) = ev z a * ev z b
  | [], b => by simp [mul, ev]
  | c :: a, b => by simp only [mul, ev_add, ev_smul, ev, ev_mul a b]; push_cast; ring

theorem ev_sum (f : ℕ → List ℚ) : ∀ n, ev z (sum f n) = ∑ r ∈ range n, ev z (f r)
  | 0 => by simp [sum, ev]
  | n + 1 => by rw [sum, ev_add, ev_sum f n, sum_range_succ]

theorem ev_data (cs : List ℤ) : ev z (data cs) = poly cs z := by
  simp only [data, ev, poly, sum_range_succ, sum_range_zero]; ring

theorem ev_le {R : ℚ} (h : ‖z‖ ≤ R) : ∀ a : List ℚ, ‖ev z a‖ ≤ size R a
  | [] => by simp [size, ev]
  | c :: a => by
    have ih := ev_le h a
    have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    simp only [size, ev]; push_cast
    refine (norm_add_le _ _).trans (add_le_add hc.le ?_)
    rw [norm_mul]
    exact mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h)

theorem ev_lip {R : ℚ} {y : ℂ} (hy : ‖y‖ ≤ R) (h : ‖z‖ ≤ R) :
    ∀ a : List ℚ, ‖ev y a - ev z a‖ ≤ lip R a * ‖y - z‖
  | [] => by simp [lip, ev]
  | c :: a => by
    have ih := ev_lip hy h a
    have e : ev y (c :: a) - ev z (c :: a) = ev y a * (y - z) + z * (ev y a - ev z a) := by simp only [ev]; ring
    rw [e]; simp only [lip]; push_cast
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (ev_le hy a) (norm_nonneg _))
      (mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h))

theorem ev_le_of {R B : ℚ} (h : ‖z‖ ≤ R) {a : List ℚ} (hB : size R a ≤ B) : ‖ev z a‖ ≤ B :=
  (ev_le h a).trans (by exact_mod_cast hB)
end Graupel.Proof.Head.Theta
