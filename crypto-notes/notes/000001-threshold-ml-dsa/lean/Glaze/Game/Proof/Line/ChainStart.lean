import Glaze.Game.Proof.Line.ChainBase
/-! # The first vector -/
noncomputable section
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped RealInnerProductSpace
namespace Chain

theorem tiny {k m : ℕ} (h : k + m ≤ 98304) : 2 ^ k * S⁻¹ ≤ 2⁻¹ ^ m := by
  obtain ⟨r, hr⟩ : ∃ r, P = k + m + r := Nat.exists_eq_add_of_le h
  rw [← inv_S, hr, pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem normal_near {G : Ints 257} {g : Vec 257} (h : ∀ i, Normal (G i) (g i)) : ‖real G - g‖ ≤ 17 * S⁻¹ ∧ ‖g‖ ≤ 1100 :=
  ⟨norm_le fun i => inv_S ▸ (h i).1, (norm_le fun i => (h i).2).trans (by norm_num)⟩

theorem off_ne {z g : Vec 257} (h : Off z g) : Orbit.Off z g := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)

theorem norm_scaled (a : Ints 257) : ‖scaled a‖ = √(∑ i, a i ^ 2 : ℤ) / 2 ^ 12 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow, sq_sqrt (Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, Int.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => by rw [Int.cast_pow, ← div_pow]; rfl

theorem scaled_le {a : Ints 257} (h : ∑ i, a i ^ 2 ≤ 4101 ^ 2) : ‖scaled a‖ ≤ 2 := by
  have : √(∑ i, a i ^ 2 : ℤ) ≤ 4101 := sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast h⟩
  rw [norm_scaled]; linarith

theorem one_le_norm {k : Ints 257} {x : Vec 257} (h : ∀ i, x i = k i) (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra c
    exact h0 (by ext i; rw [h i, not_not.1 (not_exists.1 c i)]; simp)
  exact le_trans (by rw [h i, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi) (abs_le_norm x i)

theorem direction_smul {r : ℝ} (hr : 0 < r) (x : Vec 257) : direction (r • x) = direction x := by
  rw [direction, direction, norm_smul, norm_of_nonneg hr.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

theorem sine_near {U : ℤ} {u : ℝ} (hu : |U / S - u| ≤ S⁻¹) (u1 : |u| ≤ 1 - 2⁻¹ ^ 10) : |(4 ^ P - U ^ 2).sqrt / S - √(1 - u ^ 2)| ≤ 65 * S⁻¹ := by
  have p := S_pos
  have t := tiny (k := 0) (m := 10) (by norm_num)
  have e : ((4 ^ P - U ^ 2 : ℤ) : ℝ) = S ^ 2 * (1 - (U / S) ^ 2) := by rw [Int.cast_sub, cast_SS, Int.cast_pow]; field_simp
  have U1 : |U / S| ≤ 1 := by linarith [abs_sub_abs_le_abs_sub (U / S) u]
  have U2 : 0 ≤ 1 - (U / S) ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 U1)
  have a := root_near (N := 4 ^ P - U ^ 2) (x := 1 - (U / S) ^ 2) (by rw [← Int.cast_le (R := ℝ), e, Int.cast_zero]; positivity) e.le (by linarith)
  generalize (U : ℝ) / S = x at *
  have u2 : 2⁻¹ ^ 10 ≤ 1 - u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have r : 2⁻¹ ^ 5 ≤ √(1 - u ^ 2) := le_sqrt_of_sq_le (by rw [← pow_mul]; exact u2)
  have D : |√(1 - x ^ 2) ^ 2 - √(1 - u ^ 2) ^ 2| ≤ 2 * S⁻¹ := by
    rw [sq_sqrt U2, sq_sqrt (le_trans (by positivity) u2), sub_sub_sub_cancel_left, sq_sub_sq, abs_mul, abs_sub_comm]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hu (abs_nonneg _) (by norm_num)
  have b := (Twist.sub_le_of_sq (sqrt_nonneg _) (lt_of_lt_of_le (by positivity) r) D).1.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) r)
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))

end Chain
open Chain

theorem startNear : StartNear := by
  intro k a κ r u U G g r0 hκ κ0 ha hu u1 hg off
  have p := S_pos
  have i0 := inv_pos.2 p
  have t := tiny (k := 7) (m := 300) (by norm_num)
  have n1 : ‖toward κ u g‖ = 1 :=
    Orbit.norm_toward κ0 ((sq_le_one_iff_abs_le_one _).2 (u1.trans (by norm_num))) (.inr (off_ne off))
  refine ⟨?_, by rw [norm_smul, n1, norm_norm, mul_one]⟩
  rw [within_iff, inv_S] at hu
  obtain ⟨g1, g2⟩ := normal_near hg
  have ek (i) : (r • κ) i = k i := by rw [PiLp.smul_apply, hκ, smul_eq_mul, mul_div_cancel₀ _ r0.ne']
  have e : real (fun i => k i * 2 ^ P) = r • κ := by
    ext i; rw [ek, real_apply, Int.cast_mul, cast_S, mul_div_cancel_right₀ _ p.ne']
  have z := unit_near (V := fun i => k i * 2 ^ P) (v := r • κ) (δ := S⁻¹) (n := 1) (by rw [e, sub_self, norm_zero]; exact i0.le) le_rfl le_rfl
    (one_le_norm ek (smul_ne_zero r0.ne' κ0)) (by linarith)
  rw [direction_smul r0] at z
  have y := toward_near (δ := 2 ^ 7 * S⁻¹) κ0 (z.trans (by linarith)) (g1.trans (by linarith)) g2 (hu.trans (by linarith))
    ((sine_near hu u1).trans (by linarith)) (u1.trans (by norm_num)) (.inl off) (by linarith) t
  have a2 := scaled_le ha
  unfold startBy
  generalize towardBy _ U _ G = Y at *
  have sq : squares a 0 = ∑ i, a i ^ 2 := sum_congr rfl fun i _ => if_pos (Nat.zero_le _)
  have R := root_div (A := squares a 0) (Q := 1) (sq ▸ sum_nonneg fun _ _ => sq_nonneg _) one_pos
  rw [Int.ediv_one, Int.cast_one, div_one] at R
  have R' : |((squares a 0 * 4 ^ P).sqrt : ℝ) / S / 2 ^ 12 - ‖scaled a‖| ≤ S⁻¹ := by
    rw [norm_scaled, ← sq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 12)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans R
  generalize (squares a 0 * 4 ^ P).sqrt = N at *
  refine (clip_near (by rwa [norm_smul, n1, norm_norm, mul_one]) _).trans ?_
  have b := real_div (fun i => N * Y i) (b := 2 ^ (P + 12)) (by positivity)
  rw [real_mul, smul_smul, pow_add, Int.cast_mul, cast_S, ← div_eq_inv_mul, Int.cast_pow, Int.cast_ofNat, ← div_div, ← pow_add] at b
  have t' := tiny (k := 265) (m := 0) (by norm_num)
  have c := smul_near R' y ((abs_norm _).trans_le a2) n1.le (by linarith)
  rw [inv_S]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add b c).trans (by linarith))

end Glaze.Game.Line
