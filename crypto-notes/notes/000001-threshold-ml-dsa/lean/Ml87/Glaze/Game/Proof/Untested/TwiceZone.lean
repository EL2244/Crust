import Ml87.Glaze.Game.Proof.Honest.PassingWindow
-- A copy of `Glaze.Game.Proof.Untested.TwiceZone` at the constants of ML-DSA-87.
/-! # A block that serves twice: the coin in the middle of the window, and scores near zero -/
noncomputable section
namespace Glaze.Game.Untested.Proof.TwiceRate
open Common hiding Vec
open MeasureTheory Real Classical JointTest Prem Qty Qty.Honest Glaze.Game.Run.Passing
open Finset hiding image
open scoped ENNReal
variable {ρ : Row}

/-- A score beyond about 0.53 nat. -/
def Far (θ : ℤ) : Prop := 316000000000 < |θ|
/-- Each score that is not far takes the sum into the window. -/
def Zone (ρ : Row) (E : ℤ) : Prop := ∀ θ, ¬ Far θ → ρ.InWindow (E + θ - (ρ.T' - 1) * ρ.half : ℤ)

theorem rows_half : ∀ ρ ∈ rows, (ρ.T' - 1) * ρ.bt ^ 2 ≤ 26501904 := by decide +kernel
theorem half_mem (r : ρ ∈ rows) : 0 ≤ ((ρ.T' : ℤ) - 1) * ρ.half ∧ ((ρ.T' - 1) * ρ.half : ℤ) * unit ≤ 0.1603 := by
  obtain ⟨⟨t1, t2⟩, -⟩ := rows_rate ρ r
  have h := rows_half ρ r
  have t1' : (1 : ℝ) ≤ ρ.T' := by exact_mod_cast t1
  have t2' : (ρ.T' : ℝ) ≤ 25 := by exact_mod_cast t2
  have h' : ((ρ.T' : ℝ) - 1) * ρ.bt ^ 2 ≤ 26501904 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    rwa [Nat.cast_mul, Nat.cast_sub t1, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at this
  obtain ⟨a, b⟩ := Honest.units_near (ρ.B ^ 2 / 2)
  obtain ⟨u1, u2⟩ := unit_near
  have B1 := (B_range r).1
  have B2 := pow_le_pow_left₀ (by linarith) (B_near r).2 2
  have h0 : 0 ≤ ρ.half := by
    rw [← Int.cast_nonneg_iff (R := ℝ)]
    refine nonneg_of_mul_nonneg_left (b := unit) ?_ (by linarith)
    rw [Row.half]; nlinarith
  refine ⟨mul_nonneg (by omega) h0, ?_⟩
  push_cast
  rw [mul_assoc, Row.half]
  have := mul_le_mul_of_nonneg_left (b.trans (show _ ≤ (ρ.bt : ℝ) ^ 2 / 200000000 + 1 / 10 ^ 12 by linarith [div_pow (ρ.bt : ℝ) 10000 2]))
    (show (0 : ℝ) ≤ ρ.T' - 1 by linarith)
  nlinarith
/-- Two values of the count of leading ones put the coin in the zone. -/
theorem le_zone (r : ρ ∈ rows) : .ofReal (0.1875 * exp (-(ρ.level / 1000))) ≤ mean ρ.coin fun E => ind (Zone ρ E.1) := by
  obtain ⟨h0, h1⟩ := half_mem r
  obtain ⟨u1, u2⟩ := unit_near
  have s0 := (start_mem r).1
  have s1 := (start_near ρ).2
  have w := window_mem
  generalize hh : ((ρ.T' : ℤ) - 1) * ρ.half = h at h0 h1
  obtain ⟨K, k1, k2⟩ : ∃ K : ℕ, ρ.start + h + 316000000000 ≤ K * (3 * 2 ^ 37) ∧ (K : ℤ) * (3 * 2 ^ 37) < ρ.start + h + 316000000000 + 3 * 2 ^ 37 :=
    ⟨((ρ.start + h + 316000000000 + (3 * 2 ^ 37 - 1)) / (3 * 2 ^ 37)).toNat, by omega, by omega⟩
  have l1 := log_two_gt_d9
  have l : log 2 = 3 * 2 ^ 37 * unit := by rw [unit]; field_simp
  have k3 : K * log 2 ≤ ρ.level / 1000 + 2 * log 2 := by
    have := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ).2 k2.le) (show 0 ≤ unit by linarith)
    push_cast at this
    have e : (K : ℝ) * log 2 = K * (3 * 2 ^ 37) * unit := by rw [l]; ring
    nlinarith
  have c : (10 : ℝ) * ρ.level + 51900 ≤ 6931 * ρ.chain := by exact_mod_cast (rows_rate ρ r).2.2.2.1
  have k4 : K + 1 < ρ.chain := by
    rw [← Nat.cast_lt (α := ℝ)]
    refine lt_of_mul_lt_mul_right (a := log 2) ?_ (by linarith)
    push_cast
    nlinarith [log_two_lt_d9, (Nat.cast_nonneg ρ.chain : (0 : ℝ) ≤ ρ.chain)]
  let G (n : ℕ) : ℝ≥0∞ := mean (Common.unif (Fin 128)) fun J =>
    ind (Zone ρ ((if n < ρ.chain then (n : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0))
  have one (n : ℕ) (a : K ≤ n) (b : n ≤ K + 1) : 1 ≤ G n := le_mean _ fun J _ => (ind_pos fun θ near => inWindow r <| by
    have := comb_mem J
    have := abs_le.1 (not_lt.1 near)
    rw [if_pos (by omega), Spans, hh]
    omega).ge
  simp only [Row.coin, mean_bind', mean_pure']
  refine le_trans ?_ ((le_add_right (Finset.add_le_sum (f := fun n => 2⁻¹ ^ (n + 1) * G n) (fun _ _ => zero_le) (mem_range.2 (by omega))
    (mem_range.2 k4) (Nat.succ_ne_self K).symm)).trans_eq (mean_leading ρ.chain G).symm)
  refine le_trans ?_ (add_le_add (le_mul_of_one_le_right' (one K le_rfl K.le_succ)) (le_mul_of_one_le_right' (one _ K.le_succ le_rfl)))
  have e (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n = .ofReal (2⁻¹ ^ n) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [e, e, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have x : exp (-(ρ.level / 1000)) ≤ 4 * 2⁻¹ ^ K := by
    rw [show (4 : ℝ) * 2⁻¹ ^ K = exp (2 * log 2 - K * log 2) by
      rw [exp_sub, mul_comm 2, mul_comm (K : ℝ), exp_mul, exp_mul, exp_log two_pos, rpow_natCast, rpow_two, inv_pow]; norm_num [div_eq_mul_inv]]
    exact exp_le_exp.2 (by linarith)
  simp only [pow_succ]
  linarith
/-- A free score is rarely far. -/
theorem far_le (r : ρ ∈ rows) : ∑' n, freeMass ρ.B shells n * ind (Far n) ≤ .ofReal 0.0136 := by
  have := shells_prob
  obtain ⟨u1, u2⟩ := unit_near
  have sp : 0 ≤ spread ρ 1 ∧ spread ρ 1 ≤ 0.02466 := by
    have b := pow_le_pow_left₀ (by linarith [(B_range r).1]) (B_range r).2 2
    have u : unit ^ 2 ≤ 1 / 10 ^ 10 := by nlinarith
    unfold spread s2
    constructor <;> nlinarith [sq_nonneg ρ.B, sq_nonneg unit]
  have tail {s : ℝ} (s1 : s ≤ 100) (s2 : (s ^ 2 - s) / 2 ≤ 231) :
      .ofReal (exp (-11.155)) * ∑' n, freeMass ρ.B shells n * weigh s n ≤ .ofReal 0.0068 := by
    have m := mgf_free (ρ := ρ) (h := 1) shells (freeMass_shells_le ρ.B) (by norm_num) s1
    rw [mgf_freeSum, pow_one] at m
    refine (mul_le_mul_right m _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ((exp_le_exp.2 ?_).trans (exp_neg_le 5)) (by norm_num)).trans (by norm_num))
    have := mul_le_mul_of_nonneg_left s2 sp.1
    push_cast; linarith [sp.2]
  refine (ENNReal.tsum_le_tsum (g := fun n => .ofReal (exp (-11.155)) * (freeMass ρ.B shells n * weigh 21 n) +
    .ofReal (exp (-11.155)) * (freeMass ρ.B shells n * weigh (-21) n)) fun n => ?_).trans ?_
  · rw [mul_left_comm, mul_left_comm (ENNReal.ofReal _), ← mul_add]
    refine mul_le_mul_right (ind_le fun far => ?_) _
    simp only [weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    rcases lt_abs.1 far with c | c
    · have c : (316000000000 : ℝ) ≤ n := by exact_mod_cast c.le
      exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
    · have c : (316000000000 : ℝ) ≤ -n := by exact_mod_cast c.le
      exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine (add_le_add (tail (by norm_num) (by norm_num)) (tail (by norm_num) (by norm_num))).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Untested.Proof.TwiceRate
