import RerandomisableKeys.TablesRules
/-! The error of the integer exponential. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real Finset
def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * ev l x
def add : List ℚ → List ℚ → List ℚ
  | [], m => m
  | a :: l, m => (a + m.headD 0) :: add l m.tail
def shift (m : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: l => add (c :: shift m l) ((shift m l).map (m * ·))
def bnd (h : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: l => |c| + h * bnd h l
theorem ev_add (x) : ∀ l m, ev (add l m) x = ev l x + ev m x
  | a :: l, b :: m => by simp only [add, ev, ev_add x l m, List.headD, List.tail]; push_cast; ring
  | a :: l, [] => by simp [add, ev, ev_add x l []]
  | [], _ => by simp [add, ev]
theorem ev_map (m : ℚ) (x) : ∀ l, ev (l.map (m * ·)) x = m * ev l x
  | [] => by simp [ev]
  | c :: l => by simp only [List.map, ev, ev_map m x l]; push_cast; ring
theorem ev_shift (m : ℚ) (t) : ∀ l, ev (shift m l) t = ev l (m + t)
  | [] => rfl
  | c :: l => by simp only [shift, ev_add, ev_map, ev, ev_shift m t l]; ring
theorem ev_le {h : ℚ} {t : ℝ} (ht : |t| ≤ h) : ∀ l, |ev l t| ≤ bnd h l
  | [] => by simp [ev, bnd]
  | c :: l => by
    simp only [ev, bnd]; push_cast
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_mul _ _).trans_le (mul_le_mul ht (ev_le ht l) (abs_nonneg _) ((abs_nonneg _).trans ht))))
/-- the polynomial of ex less the Taylor polynomial of 2 ^ 31 exp(-x ln 2) -/
def gap : List ℚ := add [0, -1488522228, 515882323, -119192779, 20649271, -2851416, 316243, -23239]
  (0 :: (List.range 14).map fun k => -2 ^ 31 * (-(287209 / 414355)) ^ (k + 1) / (k + 1).factorial)
theorem gap_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : |ev gap x| ≤ 3 / 2 := by
  have k : ∀ i < 16, bnd (1 / 32) (shift ((2 * i + 1 : ℕ) / 32) gap) ≤ 3 / 2 := by decide +kernel
  have i1 : ⌊16 * x⌋₊ < 16 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  have a := Nat.floor_le (show 0 ≤ 16 * x by positivity); have b := Nat.lt_floor_add_one (16 * x)
  have := ev_le (h := 1 / 32) (t := x - (2 * ⌊16 * x⌋₊ + 1) / 32) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    (shift ((2 * ⌊16 * x⌋₊ + 1 : ℕ) / 32) gap)
  rw [ev_shift] at this; push_cast at this
  rw [add_sub_cancel] at this
  exact this.trans (by have := (Rat.cast_le (K := ℝ)).2 (k _ i1); push_cast at this; exact this)
def poly (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | c :: l => c - poly x l * x
theorem horner_le (f) : ∀ l, horner f l ≤ l.headD 0
  | [] => le_rfl
  | _ :: _ => Nat.sub_le _ _
theorem horner_near {f : ℕ} (hf : f < 2 ^ 32) : ∀ l : List ℕ, l.IsChain (· ≥ ·) → |horner f l - poly (f / 2 ^ 32) l| ≤ l.length
  | [], _ => by simp [horner, poly]
  | c :: l, s => by
    have ih := abs_le.1 (horner_near hf l s.tail)
    have y : horner f l ≤ c := (horner_le f l).trans (by cases l with | nil => exact Nat.zero_le _ | cons => exact s.rel_head)
    have z : horner f l * f / 2 ^ 32 ≤ c := Nat.div_le_of_le_mul (by nlinarith)
    have x0 : (0 : ℝ) ≤ f / 2 ^ 32 := by positivity
    have x1 : (f / 2 ^ 32 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hf.le
    have a : ((horner f l * f / 2 ^ 32 : ℕ) : ℝ) ≤ horner f l * (f / 2 ^ 32) := Nat.cast_div_le.trans_eq (by push_cast; ring)
    have b : horner f l * (f / 2 ^ 32 : ℝ) < (horner f l * f / 2 ^ 32 : ℕ) + 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; exact_mod_cast (Nat.lt_div_mul_add (a := horner f l * f) (show 0 < 2 ^ 32 by norm_num)).trans_eq (by ring)
    simp only [horner, poly, List.length_cons, Nat.cast_sub z, Nat.cast_succ]
    have n := Nat.cast_nonneg (α := ℝ) l.length
    rw [abs_le]; constructor <;> nlinarith
theorem poly_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : |poly x coef - 2 ^ 31 * exp (-(log 2 * x))| ≤ 2 := by
  have g := abs_le.1 (gap_le h0 h1)
  have l := abs_le.1 log_two_near_10
  have t := exp_bound (x := -(287209 / 414355 * x)) (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (n := 15) (by norm_num)
  have t := abs_le.1 (t.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by nlinarith, by nlinarith⟩))))
  have e : ev gap x = poly x coef - 2 ^ 31 * ∑ m ∈ range 15, (-(287209 / 414355 * x)) ^ m / m.factorial := by
    simp only [gap, ev_add, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, ev, poly, coef, sum_range_succ, sum_range_zero,
      Nat.factorial]
    push_cast; ring
  have d : ∀ a b : ℝ, b ≤ 0 → |a - b| ≤ 1 / 10 ^ 10 → exp b - exp a ≤ 1 / 10 ^ 10 := fun a b b0 h => by
    have := add_one_le_exp (a - b); have e1 := exp_le_one_iff.2 b0; have := exp_pos b
    rw [show exp a = exp b * exp (a - b) by rw [← exp_add]; congr 1; ring]
    nlinarith [(abs_le.1 h).1]
  have p := log_pos one_lt_two
  have d1 := d (-(log 2 * x)) (-(287209 / 414355 * x)) (by nlinarith) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have d2 := d (-(287209 / 414355 * x)) (-(log 2 * x)) (by nlinarith) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  norm_num [Nat.factorial] at t
  rw [abs_le]; constructor <;> linarith [t.1, t.2]
/-- ex(e) is within 11 of 2 ^ (31 - e / 2 ^ 26) -/
theorem ex2_near {e : ℕ} (h : e < 2 ^ 31) : |ex2 e - 2 ^ 31 * exp (-(log 2 * e / 2 ^ 26))| ≤ 11 := by
  have m := Nat.mod_lt e (show 0 < 2 ^ 26 by norm_num)
  have a := abs_le.1 (horner_near (f := 2 ^ 6 * (e % 2 ^ 26)) (by omega) coef (by decide))
  have b := abs_le.1 (poly_near (x := (2 ^ 6 * (e % 2 ^ 26) : ℕ) / 2 ^ 32) (by positivity) (by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega)))
  have s : min (e / 2 ^ 26) 31 = e / 2 ^ 26 := by omega
  have x : exp (-(log 2 * e / 2 ^ 26)) * 2 ^ (e / 2 ^ 26) = exp (-(log 2 * ((2 ^ 6 * (e % 2 ^ 26) : ℕ) / 2 ^ 32))) := by
    have : (e : ℝ) = 2 ^ 26 * (e / 2 ^ 26 : ℕ) + (e % 2 ^ 26 : ℕ) := by exact_mod_cast (Nat.div_add_mod e (2 ^ 26)).symm
    rw [← exp_log (show (0 : ℝ) < 2 ^ (e / 2 ^ 26) by positivity), ← exp_add, log_pow]; congr 1
    push_cast [-Nat.cast_pow, Nat.cast_mul]; nth_rewrite 1 [this]; push_cast; ring
  rw [← x] at b; rw [show coef.length = 8 from rfl] at a
  rw [ex2, s]; clear x s
  generalize poly _ coef = P at *; generalize horner _ coef = y at *; generalize e / 2 ^ 26 = k at *; generalize exp _ = E at *
  have k1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have c : ((y / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ y := by exact_mod_cast Nat.div_mul_le_self y (2 ^ k)
  have d : (y : ℝ) < (y / 2 ^ k : ℕ) * 2 ^ k + 2 ^ k := by exact_mod_cast Nat.lt_div_mul_add (by positivity)
  push_cast at a
  rw [abs_le]; constructor <;> refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ k by positivity) <;> nlinarith
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.ex2_near
