import Ml87.Glaze.Centred.Game.Statement.Series
import Mathlib.Analysis.Complex.ExponentialBounds
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Masses` at the constants of ML-DSA-87.
/-! # The table of masses of the rounding -/
noncomputable section
namespace Glaze.Game.Fixed
open Real Nat
namespace Masses

/-- The weight of `y`. -/
def wt (y : ℕ) : ℝ := exp (-(y : ℝ) ^ 2 / 512)
/-- The ratio of the weights of `y + 1` and `y`. -/
def rt (y : ℕ) : ℝ := exp (-(2 * y + 1) / 512)
theorem wt_succ (y : ℕ) : wt (y + 1) = wt y * rt y := by rw [wt, wt, rt, ← exp_add]; congr 1; push_cast; ring
theorem rt_succ (y : ℕ) : rt (y + 1) = rt y * (rt 0 * rt 0) := by simp only [rt, ← exp_add]; congr 1; push_cast; ring

/-- Evaluates `x` before it goes on. -/
def now {α : Type} (x : ℕ) (f : ℕ → α) : α := x.rec (f 0) fun n _ => f (n + 1)
theorem now_eq {α : Type} (x : ℕ) (f : ℕ → α) : now x f = f x := by cases x <;> rfl
/-- The weights from `w` on, with 256 bits after the point, and `u` added after each product. -/
def chain (u g : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, w, r => w :: now (w * r / 2 ^ 256 + u) fun w' => now (r * g / 2 ^ 256 + u) fun r' => chain u g n w' r'
theorem chain_length (u g n w r : ℕ) : (chain u g n w r).length = n := by
  induction n generalizing w r with
  | zero => rfl
  | succ n ih => simp [chain, now_eq, ih]
theorem low_mul {a b : ℕ} {x y : ℝ} (ha : a ≤ 2 ^ 256 * x) (hb : b ≤ 2 ^ 256 * y) : ((a * b / 2 ^ 256 + 0 : ℕ) : ℝ) ≤ 2 ^ 256 * (x * y) := by
  rw [add_zero]
  refine cast_div_le.trans ?_
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul ha hb (cast_nonneg _) ((cast_nonneg _).trans ha)]
theorem high_mul {a b : ℕ} {x y : ℝ} (hy : 0 ≤ y) (ha : 2 ^ 256 * x ≤ a) (hb : 2 ^ 256 * y ≤ b) :
    2 ^ 256 * (x * y) ≤ ((a * b / 2 ^ 256 + 1 : ℕ) : ℝ) := by
  have h : a * b ≤ (a * b / 2 ^ 256 + 1) * 2 ^ 256 := by generalize a * b = z; omega
  have h : (a * b : ℝ) ≤ ((a * b / 2 ^ 256 + 1 : ℕ) : ℝ) * 2 ^ 256 := by exact_mod_cast h
  have := mul_le_mul ha hb (by positivity) (cast_nonneg _)
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 ^ 256 by positivity)
  linarith
theorem chain_low {g : ℕ} (hg : g ≤ 2 ^ 256 * (rt 0 * rt 0)) (n y w r : ℕ) (hw : w ≤ 2 ^ 256 * wt y) (hr : r ≤ 2 ^ 256 * rt y) :
    ∀ j < n, ((chain 0 g n w r).getD j 0 : ℕ) ≤ 2 ^ 256 * wt (y + j) := by
  induction n generalizing y w r with
  | zero => simp
  | succ n ih =>
    intro j hj
    rw [chain, now_eq, now_eq]
    cases j with
    | zero => exact hw
    | succ j =>
      rw [List.getD_cons_succ, show y + (j + 1) = y + 1 + j by ring]
      exact ih _ _ _ (wt_succ y ▸ low_mul hw hr) (rt_succ y ▸ low_mul hr hg) j (by omega)
theorem chain_high {g : ℕ} (hg : 2 ^ 256 * (rt 0 * rt 0) ≤ g) (n y w r : ℕ) (hw : 2 ^ 256 * wt y ≤ w) (hr : 2 ^ 256 * rt y ≤ r) :
    ∀ j < n, 2 ^ 256 * wt (y + j) ≤ ((chain 1 g n w r).getD j 0 : ℕ) := by
  induction n generalizing y w r with
  | zero => simp
  | succ n ih =>
    intro j hj
    rw [chain, now_eq, now_eq]
    cases j with
    | zero => exact hw
    | succ j =>
      rw [List.getD_cons_succ, show y + (j + 1) = y + 1 + j by ring]
      exact ih _ _ _ (wt_succ y ▸ high_mul (exp_pos _).le hw hr)
        (rt_succ y ▸ high_mul (mul_nonneg (exp_pos _).le (exp_pos _).le) hr hg) j (by omega)

def qLow : ℕ := 115566153525191458080916801314084994123471344707489292182304857383860301240944
def qHigh : ℕ := qLow + 2 ^ 26
def lows : List ℕ := chain 0 (qLow * qLow / 2 ^ 256 + 0) 512 (2 ^ 256) qLow
def highs : List ℕ := chain 1 (qHigh * qHigh / 2 ^ 256 + 1) 512 (2 ^ 256) qHigh
theorem q_near : (qLow : ℝ) ≤ 2 ^ 256 * rt 0 ∧ 2 ^ 256 * rt 0 ≤ qHigh := by
  have e := abs_le.1 (exp_bound (x := -(2 * (0 : ℕ) + 1) / 512) (by norm_num [abs_of_nonneg, abs_div]) (n := 20) (by norm_num))
  unfold rt qHigh qLow
  generalize exp _ = v at *
  norm_num [Finset.sum_range_succ, factorial, abs_div] at e ⊢
  constructor <;> linarith [e.1, e.2]
theorem wt_near (j : ℕ) (hj : j < 512) : (lows.getD j 0 : ℕ) ≤ 2 ^ 256 * wt j ∧ 2 ^ 256 * wt j ≤ (highs.getD j 0 : ℕ) := by
  have z : wt 0 = 1 := by simp [wt]
  have a := chain_low (low_mul q_near.1 q_near.1) 512 0 (2 ^ 256) _ (by rw [z]; norm_num) q_near.1 j hj
  have b := chain_high (high_mul (exp_pos _).le q_near.2 q_near.2) 512 0 (2 ^ 256) _ (by rw [z]; norm_num) q_near.2 j hj
  rw [zero_add] at a b
  exact ⟨a, b⟩
theorem sum_getD (l : List ℕ) : ∑ j ∈ Finset.range l.length, l.getD j 0 = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih, add_comm]; rfl
theorem floors : let T := Spec.massTable
    T.length = 225 ∧ ((T.zip lows).all fun p => p.1 * (2 * highs.sum + 1 - 2 ^ 256) ≤ 2 ^ 128 * p.2) ∧
      ((T.zip highs).all fun p => 2 ^ 128 * p.2 < (p.1 + 1) * (2 * lows.sum - 2 ^ 256)) ∧ 2 ^ 256 ≤ lows.sum ∧ 2 ^ 256 ≤ highs.sum := by
  decide +kernel

theorem wt_tail (i : ℕ) : wt (i + 512) ≤ (1 / 2) ^ i * (1 / 2 ^ 256 * (1 / 4)) := by
  have h : exp (-1) ≤ 1 / 2 := by have := exp_neg_one_lt_d9; linarith
  rw [show (1 : ℝ) / 2 ^ 256 * (1 / 4) = (1 / 2) ^ 256 * (1 / 2) ^ 2 by norm_num, ← pow_add, ← pow_add]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h _)
  rw [← exp_nat_mul, wt, exp_le_exp]
  have : (0 : ℝ) ≤ i := cast_nonneg _
  push_cast; nlinarith
theorem wt_summable : Summable wt := (summable_nat_add_iff 512).1
  (.of_nonneg_of_le (fun _ => (exp_pos _).le) wt_tail (summable_geometric_two.mul_right _))
/-- The sum over all integers. -/
def total : ℝ := 2 * ∑' y, wt y - 1
theorem total_near : ((2 * lows.sum - 2 ^ 256 : ℕ) : ℝ) ≤ 2 ^ 256 * total ∧ 2 ^ 256 * total ≤ ((2 * highs.sum + 1 - 2 ^ 256 : ℕ) : ℝ) := by
  obtain ⟨-, -, -, a, b⟩ := floors
  have s := wt_summable.sum_add_tsum_nat_add 512
  have t0 : 0 ≤ ∑' i, wt (i + 512) := tsum_nonneg fun _ => (exp_pos _).le
  have t1 : ∑' i, wt (i + 512) ≤ 2 * (1 / 2 ^ 256 * (1 / 4)) :=
    (((summable_nat_add_iff 512).2 wt_summable).tsum_le_tsum wt_tail (summable_geometric_two.mul_right _)).trans_eq
      (by rw [tsum_mul_right, tsum_geometric_two])
  have l : (lows.sum : ℝ) ≤ 2 ^ 256 * ∑ j ∈ Finset.range 512, wt j := by
    rw [← sum_getD, show lows.length = 512 from chain_length .., cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (wt_near j (Finset.mem_range.1 hj)).1
  have h : 2 ^ 256 * ∑ j ∈ Finset.range 512, wt j ≤ (highs.sum : ℝ) := by
    rw [← sum_getD, show highs.length = 512 from chain_length .., cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => (wt_near j (Finset.mem_range.1 hj)).2
  generalize lows.sum = L at *
  generalize highs.sum = H at *
  rw [cast_sub (by omega), cast_sub (by omega), total, ← s]
  push_cast
  constructor <;> linarith
theorem gauss_mass (y : ℤ) : (Common.gauss 16 0 y).toReal = wt y.natAbs / total := by
  have e (x : ℤ) : exp (-(x - 0 : ℝ) ^ 2 / (2 * 16 ^ 2)) = wt x.natAbs := by
    simp only [wt, cast_natAbs, Int.cast_abs, sq_abs]; norm_num
  have p : Summable fun n : ℕ => (fun x : ℤ => wt x.natAbs) n := by simpa using wt_summable
  have m : Summable fun n : ℕ => (fun x : ℤ => wt x.natAbs) (-n) := by simpa using wt_summable
  have z : wt 0 = 1 := by simp [wt]
  have s : ∑' x : ℤ, wt x.natAbs = total := by
    rw [Summable.tsum_of_nat_of_neg (f := fun x : ℤ => wt x.natAbs) p m, total]; simp [z, two_mul]
  have nn (n) : 0 ≤ wt n := (exp_pos _).le
  have one : 1 ≤ ∑' y, wt y := z ▸ wt_summable.le_tsum 0 fun _ _ => nn _
  have pos : 0 < total := by unfold total; linarith
  have w : ∑' x : ℤ, ENNReal.ofReal (wt x.natAbs) = ENNReal.ofReal total := by
    rw [← s, ENNReal.ofReal_tsum_of_nonneg (fun _ => nn _) (Summable.of_nat_of_neg (f := fun x : ℤ => wt x.natAbs) p m)]
  unfold Common.gauss
  simp only [e]
  rw [dif_pos ⟨by rw [w]; simpa using pos, by rw [w]; simp⟩, PMF.normalize_apply, w, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (nn _), ENNReal.toReal_ofReal pos.le, div_eq_mul_inv]
end Masses

open Masses in
theorem massesPrinted : MassesPrinted := by
  intro y hy
  have hj : y.natAbs < 225 := by have := abs_le.1 hy; omega
  obtain ⟨n, a, b, c, -⟩ := floors
  rw [JointTest.tableMass, if_pos hy, gauss_mass]
  generalize y.natAbs = j at *
  generalize Spec.massTable = T at *
  have l : lows.length = 512 := chain_length ..
  have h : highs.length = 512 := chain_length ..
  have w := wt_near j (by omega)
  have t := total_near
  generalize lows = lo at *
  generalize highs = hi at *
  have a := of_decide_eq_true (List.all_eq_true.1 a _ (List.getElem_mem (n := j) (by simp; omega)))
  have b := of_decide_eq_true (List.all_eq_true.1 b _ (List.getElem_mem (n := j) (by simp; omega)))
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at w
  simp only [List.getElem_zip] at a b
  rw [List.getD_eq_getElem _ _ (by omega)]
  have z : 2 ^ 256 ≤ 2 * lo.sum - 2 ^ 256 := by omega
  obtain ⟨H, eH⟩ : ∃ H, H = 2 * hi.sum + 1 - 2 ^ 256 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ L, L = 2 * lo.sum - 2 ^ 256 := ⟨_, rfl⟩
  rw [← eH] at a t
  rw [← eL] at b t z
  clear eH eL
  have a : ((T[j] : ℕ) : ℝ) * H ≤ 2 ^ 128 * (lo[j] : ℕ) := by exact_mod_cast a
  have b : 2 ^ 128 * ((hi[j] : ℕ) : ℝ) < ((T[j] : ℕ) + 1) * L := by exact_mod_cast b
  have z : (2 : ℝ) ^ 256 ≤ L := by exact_mod_cast z
  have pos : 0 < Masses.total := by nlinarith [t.1]
  have m : (0 : ℝ) ≤ (T[j] : ℕ) := cast_nonneg _
  have := mul_le_mul_of_nonneg_left t.2 m
  have := mul_le_mul_of_nonneg_left t.1 (show (0 : ℝ) ≤ (T[j] : ℕ) + 1 by linarith)
  rw [floor_eq_iff (by have := (exp_pos (-(j : ℝ) ^ 2 / 512)).le; unfold wt; positivity), ← mul_div_assoc, le_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> linarith [w.1, w.2]

end Glaze.Game.Fixed
