import Refine.Pingo.Proof.Draws.Tables
import Refine.Pingo.Proof.Draws.Pins.Sharp
/-! # The tables of the radius are the model's roundings -/
noncomputable section
namespace Refine.Pingo
open Real Rust pingo _root_.Pingo.Scores _root_.Pingo.Scores.Proof
open _root_.Pingo.Squares (lowEnd highEnd)
namespace Pn

def st (l : ℕ) : ℤ := (ints latent.STARTS.val)[l]!
def sc (l : ℕ) : ℤ := (ints latent.SCALES.val)[l]!
def mass (l : ℕ) : ℚ := (1 - 2⁻¹ ^ 86) * (start l / 2 ^ 32 - start (l + 1) / 2 ^ 32)
theorem ends_checked : st 0 = 8 * 2 ^ 112 ∧ ∀ l < 16, let r : ℚ := st (l + 1) / 2 ^ 112; let s : ℚ := (st (l + 1) - 1) / 2 ^ 112
    2 ≤ s ∧ 2 ≤ r ∧ s ≤ 64 ∧ 0 ≤ level l ∧ poly r 128 + odds 128 < level l * odds 128 * rootLo * lo (r ^ 2 / 2) ∧
      level l * odds 128 * rootHi * hi (s ^ 2 / 2) < poly s 128 := by
  unfold st latent.STARTS; decide +kernel
theorem scales_checked : ∀ l < 16, let w : ℚ := (st (l + 1) - 1 - st l) / 2 ^ 112
    0 ≤ w ∧ 0 < mass l ∧ 0 ≤ sc l ∧ (sc l / 2 ^ 124) ^ 256 * hi 320 * (32 * mass l * (odds 128 * rootHi)) ≤ w ∧
      w < ((sc l + 1) / 2 ^ 124) ^ 256 * lo 320 * (32 * mass l * (odds 128 * rootLo)) := by
  unfold st sc latent.STARTS latent.SCALES; decide +kernel

theorem between {l : ℕ} (hl : l < 16) : (st (l + 1) - 1 : ℝ) < 2 ^ 112 * reach 257 l ∧ 2 ^ 112 * reach 257 l < st (l + 1) := by
  obtain ⟨a, b, c, d, e, f⟩ := ends_checked.2 l hl
  have h1 := lt_edge (n := 257) (by norm_num) ((level_cast l).symm.trans_lt (lt_tail' a c d f))
  have h2 : edge 257 (l + 1) < ((st (l + 1) / 2 ^ 112 : ℚ) : ℝ) := not_le.1 fun h =>
    ((tail_lt' b d e).trans_eq ((level_cast l).trans (edge_spec (n := 257) (by norm_num) _).2.symm)).not_ge (tail_anti (n := 257) (by norm_num) h)
  push_cast at h1 h2
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)] at h2
  rw [reach]; constructor <;> linarith
theorem high_eq {l : ℕ} (hl : l < 16) : st (l + 1) - 1 = highEnd (reach 257) l := by
  obtain ⟨a, b⟩ := between hl
  exact (Int.floor_eq_iff.2 ⟨by push_cast; exact a.le, by push_cast; linarith⟩).symm
theorem low_eq : ∀ {l : ℕ}, l < 16 → st l = lowEnd (reach 257) l
  | 0, _ => ends_checked.1
  | l + 1, hl => by
    obtain ⟨a, b⟩ := between (show l < 16 by omega)
    rw [lowEnd, if_neg l.succ_ne_zero, Nat.add_sub_cancel]
    exact (Int.ceil_eq_iff.2 ⟨a, b.le⟩).symm
theorem scale_eq {l : ℕ} (hl : l < 16) : sc l = scaleOf l := by
  obtain ⟨w0, m0, s0, c1, c2⟩ := scales_checked l hl
  have hm : (mass l : ℝ) = (1 - cut) * (chance l - chance (l + 1)) := by
    rw [mass, cut, chance, chance, ranks, Nat.cast_pow]; push_cast; rfl
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have m : (0 : ℝ) < mass l := Rat.cast_pos.2 m0
  have s : (0 : ℝ) ≤ sc l := Int.cast_nonneg s0
  have p : (0 : ℝ) < rootLo := Rat.cast_pos.2 (by decide +kernel)
  have e1 := lo_le (x := 320) (by norm_num)
  have e2 := le_hi (x := 320) (by norm_num) (by norm_num)
  have w := (Rat.cast_le (K := ℝ)).2 w0
  have d1 := (Rat.cast_le (K := ℝ)).2 c1
  have d2 := (Rat.cast_lt (K := ℝ)).2 c2
  rw [Rat.cast_ofNat] at e1 e2
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one,
    Rat.cast_zero] at w d1 d2
  have r := root_sharp
  have T : 0 < 32 * (mass l : ℝ) * (odds 128 * √(π / 2)) := by have := p.trans_le r.1; positivity
  have ex (a : ℝ) : (a / 2 ^ 124 * exp (5 / 4)) ^ (256 : ℝ) = (a / 2 ^ 124) ^ 256 * exp 320 := by
    rw [rpow_ofNat, mul_pow, ← exp_nat_mul]; norm_num
  have one : exp (-5 / 4) * exp (5 / 4) = 1 := by rw [← exp_add]; norm_num
  rw [scaleOf, ← high_eq hl, ← low_eq hl, Fixed.total_eq, chiTotal_eq, ← hm, one_div]
  push_cast
  generalize ((st (l + 1) : ℝ) - 1 - st l) / 2 ^ 112 = W at w d1 d2
  have W0 := div_nonneg w T.le
  have a : (sc l : ℝ) / 2 ^ 124 * exp (5 / 4) ≤ (W / (32 * mass l * (odds 128 * √(π / 2)))) ^ (256 : ℝ)⁻¹ := by
    rw [le_rpow_inv_iff_of_pos (by positivity) W0 (by norm_num), ex, le_div_iff₀ T]
    have q : 0 ≤ ((sc l : ℝ) / 2 ^ 124) ^ 256 := pow_nonneg (div_nonneg s (by norm_num)) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_left e2 q) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r.2 o.le) (by positivity)) T.le
      (mul_nonneg q ((exp_pos _).le.trans e2))).trans d1
  have b : (W / (32 * mass l * (odds 128 * √(π / 2)))) ^ (256 : ℝ)⁻¹ < ((sc l : ℝ) + 1) / 2 ^ 124 * exp (5 / 4) := by
    rw [rpow_inv_lt_iff_of_pos W0 (by positivity) (by norm_num), ex, div_lt_iff₀ T]
    have q : 0 ≤ (((sc l : ℝ) + 1) / 2 ^ 124) ^ 256 := by positivity
    exact d2.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left e1 q) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r.1 o.le) (by positivity))
      (by positivity) (mul_nonneg q (exp_pos _).le))
  generalize (W / (32 * mass l * (odds 128 * √(π / 2)))) ^ (256 : ℝ)⁻¹ = R at a b
  have e0 := exp_pos (-5 / 4)
  have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ 2 ^ 124 * exp (-5 / 4) by positivity)
  have b' := mul_lt_mul_of_pos_left b (show 0 < 2 ^ 124 * exp (-5 / 4) by positivity)
  have k (x : ℝ) : 2 ^ 124 * exp (-5 / 4) * (x / 2 ^ 124 * exp (5 / 4)) = x := by
    rw [show 2 ^ 124 * exp (-5 / 4) * (x / 2 ^ 124 * exp (5 / 4)) = x * (exp (-5 / 4) * exp (5 / 4)) by field_simp, one, mul_one]
  rw [k] at a' b'
  exact (Int.floor_eq_iff.2 ⟨a', b'⟩).symm
end Pn

theorem pinned : Pinned := fun _ hl => ⟨Pn.low_eq hl, Pn.high_eq hl, Pn.scale_eq hl⟩

end Refine.Pingo
