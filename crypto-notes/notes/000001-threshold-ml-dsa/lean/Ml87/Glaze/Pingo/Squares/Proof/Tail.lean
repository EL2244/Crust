import Ml87.Glaze.Pingo.Squares.Proof.ScanSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Glaze.Statement.Latent
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.JointTest.Statement.Mix
import Glaze.Statement.KeyCheck
import Ml87.Glaze.Common.Tools.Subgaussian
import Ml87.Glaze.Adaptive.Proof.Refresh
-- A copy of `Pingo.Squares.Proof.Tail`, cut to what is used here, with no constant changed.
/-! # The error of one rounding: its mean and Hoeffding's lemma -/
noncomputable section
namespace Pingo.Squares
open Finset Common Relation Real
open scoped ENNReal RealInnerProductSpace

theorem sum_floor (N : ℕ) (hN : 0 < N) (z : ℤ) : ∑ w ∈ range N, (z + w) / N = z := by
  have hN' : (N : ℤ) ≠ 0 := by omega
  have step : ∀ z : ℤ, ∑ w ∈ range N, (z + 1 + w) / N = ∑ w ∈ range N, (z + w) / N + 1 := fun z => by
    have h1 := sum_range_succ (fun w : ℕ => (z + w) / (N : ℤ)) N
    have h2 := sum_range_succ' (fun w : ℕ => (z + w) / (N : ℤ)) N
    have h3 : (z + N) / (N : ℤ) = z / N + 1 := by simpa using Int.add_mul_ediv_right z 1 hN'
    have h4 : ∑ w ∈ range N, (z + 1 + w) / (N : ℤ) = ∑ w ∈ range N, (z + (w + 1 : ℕ)) / (N : ℤ) :=
      sum_congr rfl fun w _ => by push_cast; ring_nf
    simp only [Nat.cast_zero, add_zero] at h2
    omega
  induction z using Int.induction_on with
  | zero => exact sum_eq_zero fun w hw => Int.ediv_eq_zero_of_lt (by omega) (by have := mem_range.1 hw; omega)
  | succ k ih => rw [step, ih]
  | pred k ih =>
    have := step (-k - 1)
    rw [sub_add_cancel, ih] at this
    omega

variable {N n : ℕ} [NeZero N]

/-- The error of one rounding, less its mean. -/
def err (N : ℕ) (z : ℤ) (w : Fin N) : ℝ := ((z + w.val) / N : ℤ) - z / N

theorem err_mgf (z : ℤ) (t : ℝ) : mean (unif (Fin N)) (fun w => .ofReal (exp (t * err N z w))) ≤ .ofReal (exp (t ^ 2 / 8)) := by
  have hN := NeZero.pos N
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Adaptive.Refresh.mean_unif_ofReal _ fun _ => (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((Adaptive.Refresh.hoeffding (err N z) (a := (z / N : ℤ) - z / N) (W := 1) zero_le_one ?_
    (fun w => ?_) t).trans_eq (by rw [one_pow, mul_one]))
  · unfold err
    rw [sum_sub_distrib, ← Int.cast_sum, Fin.sum_univ_eq_sum_range (fun w : ℕ => (z + w) / (N : ℤ)), sum_floor N hN]
    simp; field_simp; ring
  · have h1 : z / N ≤ (z + w.val) / N := Int.ediv_le_ediv hN' (by omega)
    have h2 : (z + w.val) / N ≤ (z + 1 * N) / N := Int.ediv_le_ediv hN' (by have := w.2; omega)
    rw [Int.add_mul_ediv_right _ _ hN'.ne'] at h2
    have h3 : ((z / N : ℤ) : ℝ) ≤ ((z + w.val) / N : ℤ) := by exact_mod_cast h1
    have h4 : (((z + w.val) / N : ℤ) : ℝ) ≤ (z / N : ℤ) + 1 := by exact_mod_cast h2
    unfold err
    constructor <;> linarith

end Pingo.Squares
