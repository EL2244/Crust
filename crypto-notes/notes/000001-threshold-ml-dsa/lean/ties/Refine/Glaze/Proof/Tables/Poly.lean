import Refine.Glaze.Proof.Tables.Cosines
import Mathlib.Analysis.Calculus.MeanValue
/-! # Series as polynomials, also a little outside [-1, 1] -/
noncomputable section
namespace Refine.Glaze.Tb
open Real

theorem poly_add (w : ℝ) (a b : List ℤ) : poly w (add a b) = poly w a + poly w b := by
  induction a generalizing b with
  | nil => simp [add, poly]
  | cons x a ih => cases b with
    | nil => simp [add, poly]
    | cons y b => simp only [add, poly, ih]; push_cast; ring
theorem poly_scale (w : ℝ) (k : ℤ) (a : List ℤ) : poly w (scale k a) = k * poly w a := by
  induction a with
  | nil => simp [scale, poly]
  | cons x a ih => simp only [scale, List.map_cons, poly] at ih ⊢; rw [ih]; push_cast; ring
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: a, b => add (scale x b) (0 :: mul a b)
theorem poly_mul (w : ℝ) (a b : List ℤ) : poly w (mul a b) = poly w a * poly w b := by
  induction a with
  | nil => simp [mul, poly]
  | cons x a ih => simp only [mul, poly_add, poly_scale, poly, ih]; push_cast; ring
def der : List ℤ → List ℤ
  | [] => []
  | _ :: a => add a (0 :: der a)
theorem poly_der (a : List ℤ) (w : ℝ) : HasDerivAt (poly · a) (poly w (der a)) w := by
  induction a with
  | nil => exact hasDerivAt_const _ _
  | cons x a ih =>
    have := ((hasDerivAt_id w).mul ih).const_add (x : ℝ)
    simpa [der, poly_add, poly] using this
/-- The value at an integer. -/
def value (w : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: a => x + w * value w a
theorem poly_value (w : ℤ) (a : List ℤ) : poly w a = value w a := by
  induction a with
  | nil => simp [poly, value]
  | cons x a ih => simp [poly, value, ih]
theorem poly_le {w : ℝ} (h : |w| ≤ 3) (a : List ℤ) : |poly w a| ≤ value 3 (a.map (|·|)) := by
  induction a with
  | nil => simp [poly, value]
  | cons x a ih =>
    simp only [poly, value, List.map_cons, Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]; exact mul_le_mul h ih (abs_nonneg _) (by norm_num)))
theorem poly_lip (a : List ℤ) {w v : ℝ} (hw : |w| ≤ 3) (hv : |v| ≤ 3) :
    |poly w a - poly v a| ≤ value 3 ((der a).map (|·|)) * |w - v| :=
  (convex_Icc (-3 : ℝ) 3).norm_image_sub_le_of_norm_hasDerivWithin_le (f := (poly · a)) (f' := fun x => poly x (der a))
    (fun x _ => (poly_der a x).hasDerivWithinAt) (fun _ hx => poly_le (abs_le.2 hx) _) (abs_le.1 hv) (abs_le.1 hw)

/-- Clenshaw's rule in real numbers, and on polynomials in w = 2 x. -/
def exact (x : ℝ) : List ℤ → ℝ × ℝ
  | [] => (0, 0)
  | c :: l => (c + 2 * x * (exact x l).1 - (exact x l).2, (exact x l).1)
def clen (x : ℝ) (c : List ℤ) : ℝ := c.headD 0 + x * (exact x c.tail).1 - (exact x c.tail).2
def pair : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | c :: l => let p := pair l; (add [c] (add (0 :: p.1) (scale (-1) p.2)), p.1)
/-- Twice the series, as a polynomial in 2 x. -/
def mono (c : List ℤ) : List ℤ := let p := pair c.tail; add [2 * c.headD 0] (add (0 :: p.1) (scale (-2) p.2))
theorem poly_pair (x : ℝ) (c : List ℤ) : poly (2 * x) (pair c).1 = (exact x c).1 ∧ poly (2 * x) (pair c).2 = (exact x c).2 := by
  induction c with
  | nil => simp [pair, exact, poly]
  | cons c l ih => simp only [pair, exact, poly_add, poly_scale, poly, ih]; refine ⟨?_, trivial⟩; push_cast; ring
theorem poly_mono (x : ℝ) (c : List ℤ) : poly (2 * x) (mono c) = 2 * clen x c := by
  simp only [mono, clen, poly_add, poly_scale, poly, poly_pair]; push_cast; ring
theorem exact_cos (θ : ℝ) (c : List ℤ) (m : ℝ) :
    (exact (cos θ) c).1 * cos (m * θ) - (exact (cos θ) c).2 * cos ((m - 1) * θ) = ev θ m c := by
  induction c generalizing m with
  | nil => simp [exact, ev]
  | cons x c ih =>
    have := ih (m + 1)
    rw [show m + 1 - 1 = m by ring] at this
    simp only [exact, ev]
    linear_combination this + (exact (cos θ) c).1 * cos_step θ m
theorem clen_cos (θ : ℝ) (c : List ℤ) : clen (cos θ) c = ev θ 0 c := by
  cases c with
  | nil => simp [clen, exact, ev]
  | cons x c => have := exact_cos θ c 1; simp [clen, ev] at this ⊢; linarith

/-- The values of Chebyshev's polynomials. -/
def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * cheb x (n + 1) - cheb x n
theorem cheb_cos (θ : ℝ) : ∀ n : ℕ, cheb (cos θ) n = cos (n * θ)
  | 0 => by simp [cheb]
  | 1 => by simp [cheb]
  | n + 2 => by
    have := cos_step θ (n + 1)
    rw [cheb, cheb_cos θ (n + 1), cheb_cos θ n]; push_cast
    rw [show (n : ℝ) + 1 - 1 = n by ring, show (n : ℝ) + 1 + 1 = n + 2 by ring] at this; linarith
theorem cheb_neg (x : ℝ) : ∀ n : ℕ, cheb (-x) n = (-1) ^ n * cheb x n
  | 0 => by simp [cheb]
  | 1 => by simp [cheb]
  | n + 2 => by rw [cheb, cheb, cheb_neg x (n + 1), cheb_neg x n]; ring
theorem cheb_above {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1 + 1 / 2 ^ 12) (n : ℕ) (hn : n ≤ 32) : 1 ≤ cheb x n ∧ cheb x n ≤ 1 + n / 32 ∧
    0 ≤ cheb x (n + 1) - cheb x n ∧ cheb x (n + 1) - cheb x n ≤ (n + 1) / 2 ^ 10 := by
  induction n with
  | zero => simp [cheb]; constructor <;> linarith
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih (by omega)
    have hn : (n : ℝ) ≤ 31 := by exact_mod_cast (by omega : n ≤ 31)
    have e : cheb x (n + 1 + 1) - cheb x (n + 1) = cheb x (n + 1) - cheb x n + 2 * ((x - 1) * cheb x (n + 1)) := by rw [cheb]; ring
    have u : cheb x (n + 1) ≤ 1 + (n + 1) / 32 := by linarith
    have p : 0 ≤ (x - 1) * cheb x (n + 1) := mul_nonneg (by linarith) (by linarith)
    have q : (x - 1) * cheb x (n + 1) ≤ 1 / 2 ^ 12 * 2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    push_cast
    refine ⟨by linarith, u, by linarith, by linarith⟩
theorem cheb_le {x : ℝ} (h : |x| ≤ 1 + 1 / 2 ^ 12) (n : ℕ) (hn : n ≤ 32) : |cheb x n| ≤ 2 := by
  have up {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1 + 1 / 2 ^ 12) : |cheb x n| ≤ 2 := by
    obtain ⟨a, b, -⟩ := cheb_above h1 h2 n hn
    have : (n : ℝ) ≤ 32 := by exact_mod_cast hn
    rw [abs_le]; constructor <;> linarith
  obtain ⟨l, r⟩ := abs_le.1 h
  rcases le_total 1 x with a | a
  · exact up a r
  rcases le_total x (-1) with b | b
  · have := up (x := -x) (by linarith) (by linarith)
    rwa [cheb_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
  · rw [← cos_arccos b a, cheb_cos]; exact (abs_cos_le_one _).trans one_le_two
theorem terms_wide {t : ℤ} {x : ℝ} (e : x = t / 2 ^ 112) (h : |x| ≤ 1 + 1 / 2 ^ 12) (c : List ℤ) (m : ℕ) (hm : m + c.length ≤ 32) :
    |((Nm.terms c t).1 - (exact x c).1) * cheb x (m + 1) - ((Nm.terms c t).2 - (exact x c).2) * cheb x m| ≤ 2 * c.length := by
  induction c generalizing m with
  | nil => simp [Nm.terms, exact]
  | cons y c ih =>
    rw [List.length_cons] at hm
    have i := ih (m + 1) (by omega)
    have f := floor_near (2 * t * (Nm.terms c t).1)
    show |(((y + 2 * t * (Nm.terms c t).1 / 2 ^ 112 - (Nm.terms c t).2 : ℤ) : ℝ) - (y + 2 * x * (exact x c).1 - (exact x c).2)) *
      cheb x (m + 1) - (((Nm.terms c t).1 : ℝ) - (exact x c).1) * cheb x m| ≤ _
    generalize 2 * t * (Nm.terms c t).1 / 2 ^ 112 = u at f ⊢
    generalize (Nm.terms c t).1 = b₁ at *
    generalize (Nm.terms c t).2 = b₂ at *
    have k : |((u : ℝ) - ((2 * t * b₁ : ℤ) : ℝ) / 2 ^ 112) * cheb x (m + 1)| ≤ 1 * 2 := by
      rw [abs_mul]; exact mul_le_mul f (cheb_le h _ (by omega)) (abs_nonneg _) one_pos.le
    have s : (((y + u - b₂ : ℤ) : ℝ) - (y + 2 * x * (exact x c).1 - (exact x c).2)) * cheb x (m + 1) - (b₁ - (exact x c).1) * cheb x m =
        ((u : ℝ) - ((2 * t * b₁ : ℤ) : ℝ) / 2 ^ 112) * cheb x (m + 1) +
          ((b₁ - (exact x c).1) * cheb x (m + 1 + 1) - (b₂ - (exact x c).2) * cheb x (m + 1)) := by
      rw [cheb]; push_cast; rw [e]; ring
    rw [s, List.length_cons, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith)
/-- The program gives the series up to two units for each term. -/
theorem chebyshev_wide {t : ℤ} (h : |(t : ℝ) / 2 ^ 112| ≤ 1 + 1 / 2 ^ 12) (c : List ℤ) (hc : c.length = 32) :
    |(Normal.chebyshev c t : ℝ) - clen (t / 2 ^ 112) c| ≤ 64 := by
  have l : c.tail.length = 31 := by simp [hc]
  have i := terms_wide rfl h c.tail 0 (by omega)
  have f := floor_near (t * (Nm.terms c.tail t).1)
  show |((c.headD 0 + t * (Nm.terms c.tail t).1 / 2 ^ 112 - (Nm.terms c.tail t).2 : ℤ) : ℝ) - _| ≤ _
  generalize t * (Nm.terms c.tail t).1 / 2 ^ 112 = u at f ⊢
  simp only [cheb, l, mul_one, clen] at i ⊢
  push_cast at f i ⊢
  have := abs_le.1 i; have := abs_le.1 f
  rw [abs_le]; constructor <;> nlinarith

/-- The coefficients in cosines of a polynomial in 2 cos θ. -/
def turn (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | c :: t => add (x :: (c + c) :: t) t
def cs : List ℤ → List ℤ
  | [] => []
  | x :: a => turn x (cs a)
theorem ev_cs (θ : ℝ) (a : List ℤ) : ev θ 0 (cs a) = poly (2 * cos θ) a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [cs, poly, ← ih, ← ev_twice]
    cases cs a <;> simp [turn, twice, ev_add, ev]; ring
/-- Bounds on a polynomial on [-2, 2], from its coefficients in cosines. -/
theorem poly_between (a : List ℤ) {w : ℝ} (h : w ∈ Set.Icc (-2 : ℝ) 2) : let c := cs a
    |poly w a| ≤ size c ∧ |poly w a - c.headD 0| ≤ size c.tail := by
  have e := ev_cs (arccos (w / 2)) a
  rw [cos_arccos (by linarith [h.1]) (by linarith [h.2]), show 2 * (w / 2) = w by ring] at e
  rw [← e]
  refine ⟨ev_le .., ?_⟩
  cases cs a with
  | nil => simp [ev, size]
  | cons x c => simpa [ev] using ev_le _ c _

end Refine.Glaze.Tb
