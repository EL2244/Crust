import Refine.GlazeJoined.Proof.Turn.Matrix
/-! # The matrix at 13 bits stretches no vector by more than 8,450 -/
noncomputable section
namespace Refine.GlazeJoined.Turn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze Glaze.Rotation

theorem weighted {ι : Type} (s : Finset ι) (a : ι → ℝ) (E : ι → Space) (c : ℝ) (h : ∀ j, ‖E j‖ ≤ c) :
    ‖∑ j ∈ s, a j • E j‖ ^ 2 ≤ (∑ j ∈ s, a j ^ 2) * (#s * c ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)))) 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  simp
theorem stretch {r : Rot} (h : ranges.rotation r) (f : Flow) (a : ℕ → ℤ) :
    ∑ t ∈ range 257, (∑ j ∈ range 257, entry13 f r (257 * t + j) * a j) ^ 2 ≤ 8450 ^ 2 * ∑ j ∈ range 257, a j ^ 2 := by
  set Q := exact (coarse r) r.signs
  let D (j : Fin 257) : Space := WithLp.toLp 2 fun t : Fin 257 => (entry13 f r (257 * t.val + j.val) : ℝ) - column r j t / 2 ^ 27
  let E (j : Fin 257) : Space := vec (column r j) - ((2 : ℝ) ^ 40) • Q (EuclideanSpace.single j 1)
  have hD (j t : Fin 257) : D j t ^ 2 ≤ 1 := by
    have hi := t.isLt
    have hj := j.isLt
    show ((entry13 f r (257 * t.val + j.val) : ℝ) - column r j t / 2 ^ 27) ^ 2 ≤ 1
    rw [entry13, show (257 * t.val + j.val) % 257 = j.val by omega, show (257 * t.val + j.val) / 257 = t.val by omega]
    have hu := Nat.mod_lt (number (read f (4 * (257 * t.val + j.val)) 4)) (show 0 < 2 ^ 27 by positivity)
    generalize number _ % 2 ^ 27 = u at hu
    generalize column r j t = x
    have b1 : ((2 ^ 27 * ((x + u) / 2 ^ 27) : ℤ) : ℝ) ≤ ((x + 2 ^ 27 : ℤ) : ℝ) := by exact_mod_cast (by omega)
    have b2 : ((x - 2 ^ 27 : ℤ) : ℝ) ≤ ((2 ^ 27 * ((x + u) / 2 ^ 27) : ℤ) : ℝ) := by exact_mod_cast (by omega)
    generalize (x + u) / 2 ^ 27 = m at b1 b2
    push_cast at b1 b2
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  have n : ‖vec a‖ ^ 2 = ∑ j : Fin 257, (a j : ℝ) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have va : vec a = ∑ j : Fin 257, (a j : ℝ) • (EuclideanSpace.single j 1 : Space) := by ext i; simp [Rotation.vec, Pi.single_apply]
  have split : vec (fun t => ∑ j ∈ range 257, entry13 f r (257 * t + j) * a j) =
      ((2 : ℝ) ^ 13) • Q (vec a) + ((1 / 2 ^ 27 : ℝ) • ∑ j : Fin 257, (a j : ℝ) • E j + ∑ j : Fin 257, (a j : ℝ) • D j) := by
    ext t
    rw [va, map_sum]
    simp only [Rotation.vec, ← Fin.sum_univ_eq_sum_range (fun j => entry13 f r (257 * t.val + j) * a j), PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, map_smul, smul_eq_mul, mul_sum, ← sum_add_distrib, E, D, PiLp.sub_apply]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have d1 : ‖∑ j : Fin 257, (a j : ℝ) • D j‖ ≤ 257 * ‖vec a‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((norm_sq_le _ (257 * ‖vec a‖ ^ 2) fun t => ?_).trans (by nlinarith))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [← n, mul_comm]
    refine mul_le_mul_of_nonneg_right ((sum_le_card_nsmul univ _ 1 fun j _ => hD j t).trans ?_) (by positivity)
    simp
  have d2 : ‖∑ j : Fin 257, (a j : ℝ) • E j‖ ≤ 2 ^ 27 * ‖vec a‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((weighted univ _ E 4213258 (column_near h)).trans ?_)
    rw [← n, card_univ, Fintype.card_fin]
    push_cast
    nlinarith [sq_nonneg ‖vec a‖]
  have t : ‖vec (fun t => ∑ j ∈ range 257, entry13 f r (257 * t + j) * a j)‖ ≤ 8450 * ‖vec a‖ := by
    rw [split]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  have g := pow_le_pow_left₀ (norm_nonneg _) t 2
  rw [mul_pow, norm_vec, norm_vec] at g
  exact_mod_cast g

theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    exact congrArg (· :: _) (Fin.ext (Nat.mod_mul_right_mod ..))
theorem seed_spec (toss : Std.Array U8 64#usize) :
    glaze_joined.rotation.seed toss ⦃ a => bytes a.val = digest cshake "glaze-joined/rotations" [bytes toss.val] ⦄ := by
  have nm : Named (Rust.toStr "glaze-joined/rotations") "glaze-joined/rotations" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  unfold glaze_joined.rotation.seed
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with draw_new_spec nm (Array.make 1#usize [toss.to_slice]).to_slice (by simp) as ⟨d, g⟩
  rw [show parts _ = [bytes toss.val] by simp [parts]] at g
  step with fill_spec d _ g as ⟨d1, s1, f1, f2, f3⟩
  rw [back_val _ _ (by simpa using f1), f2]; simp [digest]

end Refine.GlazeJoined.Turn
