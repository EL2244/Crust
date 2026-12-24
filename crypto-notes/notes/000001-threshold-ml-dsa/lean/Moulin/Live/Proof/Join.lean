import Moulin.Live.Statement
import Common.Tools.Norm
/-! # From the reach of each coefficient to the verifier's bound -/
noncomputable section
namespace Moulin.Live
open Common Finset

theorem join : Join := fun g n x y d o cs hg near ho hc hr => by
  refine lt_of_le_of_lt (size_centred_modq _) ?_
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hP : (0 : ℝ) < P := by unfold P; positivity
  unfold size
  rw [Finset.sup_lt_iff (by norm_num)]
  intro k _
  have hk := hr k
  unfold reach at hk
  have hy : |(y k : ℝ)| ≤ |(x k : ℝ)| / (2 * g) + ((n + 1) / 2 + |(d k : ℝ)| / P + |(x k : ℝ)| / (2 * g * P)) := by
    have := abs_sub_abs_le_abs_sub (y k : ℝ) (x k / (2 * g))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * g)] at this
    linarith [near k]
  have hcs : |(cs k : ℝ)| ≤ 196 := by
    have : (cs k).natAbs ≤ size cs := Finset.le_sup (f := fun i => (cs i).natAbs) (mem_univ k)
    have h2 : ((cs k).natAbs : ℝ) ≤ 196 := by exact_mod_cast this.trans hc
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  have hob : |(o k : ℝ)| ≤ 1 := by exact_mod_cast ho k
  have hw : |((y + o + cs) k : ℝ)| < 524092 := by
    simp only [Pi.add_apply, Int.cast_add]
    have e : |(x k : ℝ)| * (1 + 1 / P) / (2 * g) = |(x k : ℝ)| / (2 * g) + |(x k : ℝ)| / (2 * g * P) := by
      field_simp
    calc |(y k : ℝ) + o k + cs k| ≤ |(y k : ℝ)| + |(o k : ℝ)| + |(cs k : ℝ)| := (abs_add_le _ _).trans (by linarith [abs_add_le (y k : ℝ) (o k)])
      _ < 524092 := by rw [e] at hk; linarith
  have : (((y + o + cs) k).natAbs : ℝ) < 524092 := by rwa [Nat.cast_natAbs, Int.cast_abs]
  exact_mod_cast this
end Moulin.Live
