import Glaze.Centred.Game.Statement.Whole
-- A copy of `Glaze.Finer.Game.Proof.Tame` for lists of rows, files and three widths.
-- A part of `Glaze.Game.Proof.Whole` for lists of rows, files and three widths.
/-! # A rotation that is near Haar is tame -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Real Finset

theorem nearHaarTame : NearHaarTame := by
  intro R h w hw a
  have hω : w.word ∈ R.law.support := by
    obtain ⟨x, hx, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    rw [(PMF.mem_support_pure_iff _ _).1 hw]
    exact hx
  set y : Vec 257 := WithLp.toLp 2 fun t => (a t : ℝ)
  set u : Vec 257 := WithLp.toLp 2 fun i => ∑ t, ((w.rounded i t : ℝ) - (R.computed w.word i t : ℝ) / 2 ^ 26) * a t
  have near (i t) : |(w.rounded i t : ℝ) - (R.computed w.word i t : ℝ) / 2 ^ 26| ≤ 1 := by
    have h1 := Int.emod_nonneg (R.computed w.word i t + (w.coins i t).val) (by norm_num : (2 ^ 26 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (R.computed w.word i t + (w.coins i t).val) (by norm_num : (0 : ℤ) < 2 ^ 26)
    have h3 := Int.mul_ediv_add_emod (R.computed w.word i t + (w.coins i t).val) (2 ^ 26)
    have h4 := (w.coins i t).2
    have a1 : (2 ^ 26 * w.rounded i t - R.computed w.word i t : ℤ) ≤ 2 ^ 26 := by unfold Twist.rounded; omega
    have a2 : (-2 ^ 26 : ℤ) ≤ 2 ^ 26 * w.rounded i t - R.computed w.word i t := by unfold Twist.rounded; omega
    have b1 : (2 ^ 26 * w.rounded i t - R.computed w.word i t : ℝ) ≤ 2 ^ 26 := by exact_mod_cast a1
    have b2 : (-2 ^ 26 : ℝ) ≤ 2 ^ 26 * w.rounded i t - R.computed w.word i t := by exact_mod_cast a2
    rw [abs_le]; constructor <;> linarith
  have hy : ‖y‖ ^ 2 = ∑ t, (a t : ℝ) ^ 2 := by simp [y, EuclideanSpace.norm_sq_eq]
  have hu : ‖u‖ ≤ 257 * ‖y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, hy, EuclideanSpace.norm_sq_eq]
    calc _ ≤ ∑ _i : Fin 257, 257 * ∑ t, (a t : ℝ) ^ 2 := sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]
          refine (sum_mul_sq_le_sq_mul_sq univ (fun t => (w.rounded i t : ℝ) - (R.computed w.word i t : ℝ) / 2 ^ 26)
            fun t => (a t : ℝ)).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun t _ => sq_nonneg (a t : ℝ)))
          calc _ ≤ ∑ _t : Fin 257, (1 : ℝ) := sum_le_sum fun t _ => (sq_le_one_iff_abs_le_one _).2 (near i t)
            _ = 257 := by simp
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have e : (WithLp.toLp 2 fun i => ((∑ t, w.rounded i t * a t : ℤ) : ℝ) : Vec 257) = (2 ^ 14 : ℝ) • R.mean w.word y + u := by
    ext i
    simp only [Rotation.mean, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y, u, mul_sum, ← sum_add_distrib]
    push_cast
    exact sum_congr rfl fun t _ => by ring
  have n : ‖(2 ^ 14 : ℝ) • R.mean w.word y + u‖ ≤ 16712 * ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [h.norm _ hω y, norm_nonneg y]
  have s := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [← e, mul_pow, hy, EuclideanSpace.norm_sq_eq] at s
  simp only [Real.norm_eq_abs, sq_abs] at s
  exact_mod_cast s

end Glaze.Game
