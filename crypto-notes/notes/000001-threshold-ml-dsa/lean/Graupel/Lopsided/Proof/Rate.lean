import Graupel.Lopsided.Proof.Labels
import Graupel.Lopsided.Proof.Windows
import Graupel.Proof.Top.LiveWeight
/-! # The window's facts hold, and the simulator accepts each value with chance 0.5 or more -/
noncomputable section
namespace Graupel.Lopsided
open Finset Real Graupel.Rejection Mldsa.LawG.VG Graupel.Proof Graupel.Lopsided.Win
open Graupel.Proof.Head (tau tails)
open Graupel.Proof.Head.Win (nat_pos nat_lo tau_lo tt_real base_lo base_pos lift_lo front_pos point weight)
open Graupel.Live (geometric)

theorem windows : Windows noiseChance scale :=
  Win.windows_of Head.tails Head.near (Head.smooth_of Head.tails Head.curve) Win.run_ok
    (Win.average_of Head.curve Win.shape_ok) Win.shape_ok
theorem rate_low (l : Fin P4) : 0.5 ≤ acceptRate l := by
  obtain ⟨a, O, h, h', z0, z, C⟩ := run_ok l l.2
  have least := windows.least l l.2
  rw [entry8, ref_start C ⟨le_rfl, z0, fun j hj => (z j hj).trans (by norm_num)⟩ h] at least
  have damped := abs_le.1 (Label.damped l)
  have n0 := nat_pos; have n1 := nat_lo; have t0 := tau_lo
  have start : 0.518 ≤ exp (-0.6561 : ℝ) := by
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact (exp_bound' (n := 5) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num [sum_range_succ, Nat.factorial])
  have last : exp (-((2944 : ℕ) * tau)) ≤ 0.031 := by
    have : (3.2 : ℝ) ≤ exp 1.2 := le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 4)
    have three : (3.2 : ℝ) ^ 3 ≤ exp ((2944 : ℕ) * tau) := (pow_le_pow_left₀ (by norm_num) this 3).trans (by
      rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num) three).trans (by norm_num)
  have sum : 0.518 * ∑ j ∈ range 2944, exp (-(j * tau)) ≤ weight a O 2944 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => (mul_le_mul_of_nonneg_right start (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have u := (Int.cast_le (R := ℝ)).2 (abs_le.1 (z j (mem_range.1 hj))).2
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, tt_real] at u
    have v : (a : ℝ) ≤ 41394750467 := by exact_mod_cast h'
    have : point a O j ≤ 0.6561 + j * tau := by
      rw [point, tau, div_le_iff₀ n0, add_mul, mul_assoc, show P4 / (4096 * natScale) * natScale = P4 / 4096 by field_simp, tt_real,
        Int.cast_add]
      linarith
    linarith
  have big : 0.5019 ≤ tau * weight a O 2944 := by
    have u := geometric (τ := tau) 2944
    have v := mul_le_mul_of_nonneg_left sum (le_trans (by norm_num) t0 : 0 ≤ tau)
    rw [mul_left_comm] at v
    generalize tau * ∑ j ∈ range 2944, exp (-(j * tau)) = S at u v
    generalize exp (-((2944 : ℕ) * tau)) = x at u last
    generalize tau * weight a O 2944 = y at v
    clear * - u v last
    norm_num at *
    linarith
  have w0 : 0 ≤ weight a O 2944 := sum_nonneg fun _ _ => (exp_pos _).le
  have sc : 1 / natScale ≤ scale := (base_lo.trans (le_mul_of_one_le_right base_pos.le (lift_lo tails))).trans
    (le_mul_of_one_le_right (front_pos tails).le (by norm_num))
  have low' : tau * weight a O 2944 * (1 - 1717 / 10 ^ 15) ≤ P4 * TestPlan.acceptedMass signingPlan noiseChance l := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sc (by norm_num))
      (mul_nonneg share_pos.le w0)).trans least) (Nat.cast_nonneg _))
    rw [tau, show share = 1 / 4096 by rw [share, show signingPlan.maskBits = 12 from rfl]; norm_num]
    exact le_of_eq (by field_simp)
  have t : (0 : ℝ) < P4 := by rw [tt_real]; norm_num
  show _ ≤ TestPlan.acceptedMass signingPlan noiseChance l / ((1 + Band.eval P4 lowBand bandDamping l) / P4)
  obtain ⟨d1, d2⟩ := damped
  generalize Band.eval P4 lowBand bandDamping l = x at d1 d2
  generalize tau * weight a O 2944 = y at big low'
  clear * - d1 d2 big low' t
  rw [div_div_eq_mul_div, le_div_iff₀ (by norm_num at d1; linarith), mul_comm _ (P4 : ℝ)]
  generalize P4 * TestPlan.acceptedMass signingPlan noiseChance l = w at low'
  norm_num at *
  linarith
end Graupel.Lopsided
