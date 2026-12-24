import MoulinMajority.Live.Hints.Proof.CrossingMix
import MoulinMajority.Live.Hints.Proof.CrossingCheck
/-! # The table bounds the mass of the mixtures -/
noncomputable section
namespace MoulinMajority.Live.Hints.Cross
open Common Finset Classical Real
open scoped ENNReal

def unit : ℝ := 1023 / (1385600 * 2 ^ 40)
theorem unit_pos : 0 < unit := by unfold unit; positivity
theorem ex_sound (p : ℕ) : exp (-((p : ℝ) / 32) ^ 2 / (2 * 17279 ^ 2)) * 2 ^ 40 ≤ ex p := by
  have hz : (0 : ℝ) < zed := by norm_num [zed]
  set u : ℝ := p ^ 2 / zed with hu
  have u0 : 0 ≤ u := by positivity
  have e : -((p : ℝ) / 32) ^ 2 / (2 * 17279 ^ 2) = -((64 : ℕ) * u) := by rw [hu]; norm_num [zed]; ring
  set N : ℕ := 6 * zed ^ 3 + 6 * zed ^ 2 * p ^ 2 + 3 * zed * p ^ 4 + p ^ 6 with hN
  set D : ℕ := 6 * zed ^ 3 with hD
  have D0 : (0 : ℝ) < D := by rw [hD]; push_cast; positivity
  have N0 : 0 < N := by rw [hN]; have : 0 < 6 * zed ^ 3 := by exact_mod_cast D0
                        omega
  have low : (N : ℝ) / D ≤ exp u := by
    refine le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg u0 4)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, hN, hD, hu]
    push_cast; field_simp; ring
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have up : exp (-((64 : ℕ) * u)) ≤ (D : ℝ) ^ 64 / N ^ 64 := by
    rw [exp_neg, exp_nat_mul, ← div_pow, ← inv_pow, ← inv_div]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) low) _
  have nat : ((2 ^ 40 * D ^ 64 : ℕ) : ℝ) ≤ (N ^ 64 * ex p : ℕ) := Nat.cast_le.2 (Nat.lt_mul_div_succ _ (pow_pos N0 64)).le
  rw [e]
  refine (mul_le_mul_of_nonneg_right up (by positivity)).trans ?_
  push_cast at nat
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith
/-- Point i of the grid. -/
def pt (i : ℕ) : ℝ := (1023 * i - 2807472) / 32
theorem piece_le (i : ℕ) : piece (pt i) ≤ .ofReal unit * at' i := by
  rw [piece, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul unit_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := ex_sound (1023 * i - 2807472 + (2807472 - 1023 * i))
  have e : (((1023 * i - 2807472 + (2807472 - 1023 * i) : ℕ) : ℝ) / 32) ^ 2 = pt i ^ 2 := by
    rcases le_total (1023 * i) 2807472 with c | c
    · rw [Nat.sub_eq_zero_of_le c, zero_add, Nat.cast_sub c, pt]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le c, add_zero, Nat.cast_sub c, pt]; push_cast; ring
  rw [e] at h
  rw [at', unit]
  generalize exp _ = x at h ⊢
  generalize ((ex _ : ℕ) : ℝ) = y at h ⊢
  nlinarith
def mass (i : ℕ) : ℝ≥0∞ := ∑' j : ℕ, piece (pt i + 1023 / 32 * j)
theorem mass_succ (i : ℕ) : mass i = piece (pt i) + mass (i + 1) := by
  rw [mass, tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, mul_zero, add_zero]
  refine congrArg _ (tsum_congr fun j => congrArg piece ?_)
  simp only [pt]; push_cast; ring
theorem mass_last : mass 5473 ≤ 109 * piece (pt 5473) := by
  have one (j : ℕ) : piece (pt 5473 + 1023 / 32 * j) ≤ piece (pt 5473) * .ofReal (108 / 109) ^ j := by
    rw [piece, piece, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have r : exp (-0.0093) ≤ 108 / 109 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (0.0093 : ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le r j) (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp, pt]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast; nlinarith [sq_nonneg (j : ℝ)]
  refine (ENNReal.tsum_le_tsum one).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_ofNat 109]
  norm_num

/-- What the check says of the table of tails. -/
structure Table (P : ℕ) : Prop where
  low : ∀ k < 704, top ≤ field P k
  step : ∀ k < 2736, 7 * at' (2 * k) + at' (2 * k + 1) + field P (705 + k) ≤ field P (704 + k) + 6 * at' (2 * k + 2)
  last : 7 * at' 5472 + 109 * at' 5473 ≤ field P 3440
  high : ∀ k < 960, field P 3440 ≤ field P (3440 + k)
variable {P : ℕ}
theorem mass_le (H : Table P) {k : ℕ} (hk : k ≤ 2736) : mass (2 * k) + .ofReal unit * (6 * at' (2 * k) : ℕ) ≤ .ofReal unit * field P (704 + k) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [mass_succ]
    refine (add_le_add (add_le_add (piece_le _) (mass_last.trans (mul_le_mul_right (piece_le _) _))) le_rfl).trans ?_
    rw [mul_left_comm, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    have := H.last
    exact_mod_cast (by omega : at' 5472 + 109 * at' 5473 + 6 * at' 5472 ≤ field P 3440)
  | of_succ k hk ih =>
    have fin : ENNReal.ofReal unit * (6 * at' (2 * (k + 1)) : ℕ) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
    refine (ENNReal.add_le_add_iff_right fin).1 ?_
    rw [mass_succ, mass_succ]
    calc _ = piece (pt (2 * k)) + piece (pt (2 * k + 1)) + .ofReal unit * (6 * at' (2 * k) : ℕ) +
          (mass (2 * (k + 1)) + .ofReal unit * (6 * at' (2 * (k + 1)) : ℕ)) := by rw [show 2 * k + 1 + 1 = 2 * (k + 1) from rfl]; ring
      _ ≤ .ofReal unit * at' (2 * k) + .ofReal unit * at' (2 * k + 1) + .ofReal unit * (6 * at' (2 * k) : ℕ) + .ofReal unit * field P (704 + (k + 1)) :=
          add_le_add (add_le_add (add_le_add (piece_le _) (piece_le _)) le_rfl) ih
      _ ≤ _ := by
          rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
          refine mul_le_mul_right ?_ _
          have := H.step k hk
          rw [show 705 + k = 704 + (k + 1) by omega, show 2 * k + 2 = 2 * (k + 1) from rfl] at this
          exact_mod_cast (by omega : at' (2 * k) + at' (2 * k + 1) + 6 * at' (2 * k) + field P (704 + (k + 1)) ≤ field P (704 + k) + 6 * at' (2 * (k + 1)))

/-- The least entry that bounds the tail from d on. -/
def tail (P : ℕ) (d : ℝ) : ℝ := (range 2737).inf' (by simp) fun k =>
  if 1023 / 16 * ((k : ℝ) - 1368) ≤ d + 259 then min 1 (unit * field P (704 + k)) else 1
theorem tail_nonneg (d : ℝ) : 0 ≤ tail P d := le_inf' _ _ fun k _ => by
  split_ifs
  exacts [le_min zero_le_one (mul_nonneg unit_pos.le (Nat.cast_nonneg _)), zero_le_one]
theorem tail_le_one (d : ℝ) : tail P d ≤ 1 := (inf'_le _ (mem_range.2 (by norm_num : 0 < 2737))).trans (by
  split_ifs
  exacts [min_le_left .., le_rfl])
theorem tail_mixed (H : Table P) (d κ : ℝ) : Mixed 165 (fun z => bell s₂ (z - κ) * ind (d ≤ z - κ)) (.ofReal (tail P d)) := by
  have one : Mixed 165 (fun z => bell s₂ (z - κ) * ind (d ≤ z - κ)) (.ofReal 1) :=
    (Mixed.bell κ (by linarith [s₂_bounds.1])).mono (fun z => mul_le_of_le_one_right' (ind_le_one _)) ENNReal.ofReal_one.ge
  obtain ⟨k, hk, e⟩ := exists_mem_eq_inf' (s := range 2737) (by simp) fun k =>
    if 1023 / 16 * ((k : ℝ) - 1368) ≤ d + 259 then min 1 (unit * field P (704 + k)) else 1
  rw [tail, e]
  split_ifs with c
  swap; · exact one
  rcases min_cases 1 (unit * field P (704 + k)) with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [m]
  · exact one
  have hk' : k ≤ 2736 := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hr : (k : ℝ) ≤ 2736 := by exact_mod_cast hk'
  refine (mixTail κ (pt (2 * k)) (by rw [pt]; push_cast; linarith)).mono (fun z => mul_le_mul_right (ind_mono fun h => ?_) _) ?_
  · rw [pt]; push_cast; linarith
  · rw [ENNReal.ofReal_mul unit_pos.le, ENNReal.ofReal_natCast]
    refine le_trans (add_le_add le_rfl ((mul_le_mul_right (piece_le _) _).trans_eq ?_)) (mass_le H hk')
    push_cast; ring
/-- The table with its last value repeated. -/
def tau (P k : ℕ) : ℕ := if k < 3440 then field P k else field P 3440
theorem one_le_top : 1 ≤ unit * top := by norm_num [unit, top]
theorem tail_le (H : Table P) {d : ℝ} {k : ℕ} (h : 1023 / 16 * ((k : ℝ) - 2072) ≤ d + 259) : tail P d ≤ unit * tau P k := by
  have at_ (m : ℕ) (hm : m ≤ 2736) (c : 1023 / 16 * ((m : ℝ) - 1368) ≤ d + 259) : tail P d ≤ unit * field P (704 + m) :=
    (inf'_le _ (mem_range.2 (Nat.lt_succ_of_le hm))).trans (by rw [if_pos c]; exact min_le_right ..)
  unfold tau
  split_ifs with c
  · rcases lt_or_ge k 704 with l | l
    · exact (tail_le_one d).trans (one_le_top.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (H.low k l)) unit_pos.le))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      exact at_ m (by omega) (by push_cast at h; linarith)
  · have : (3440 : ℝ) ≤ k := by exact_mod_cast not_lt.1 c
    exact at_ 2736 le_rfl (by push_cast; linarith)
theorem tau_le (H : Table P) {k : ℕ} (h : k < 4400) : tau P k ≤ field P k := by
  unfold tau
  split_ifs with c
  · exact le_rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    exact H.high m (by omega)
end MoulinMajority.Live.Hints.Cross
