import Glaze.Anchor.Statement.Image
import Glaze.Anchor.Proof.ImageRoot
import Glaze.Anchor.Proof.ImageCount
/-! # The count at the numbers of the anchor -/
noncomputable section
namespace Glaze.Anchor
open Common Classical Finset Real Split
open Glaze.Lasting (chance)
open Glaze.Samples (Q)

theorem chance_mono {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ a, E a → E' a) : chance E ≤ chance E' := by
  unfold chance
  gcongr with a
  exact h a

theorem length_le_iff {m : ℕ} (v : Vec m (ZMod Q)) {B : ℝ} (hB : 0 ≤ B) : length v ≤ B ↔ (sqLen v : ℝ) ≤ B ^ 2 := by
  rw [length, sqrt_le_left hB, sqLen]
  push_cast
  rfl

/-- A width over 2 has a Gaussian sum under `2.50665` times the width. -/
theorem theta_le {s : ℝ} (hs : 2 ≤ s) : Gauss.theta s 0 ≤ 2.50665 * s := by
  have h1 : √(2 * π) ≤ 2.50664 := by
    rw [sqrt_le_left (by norm_num)]
    have := pi_lt_d6
    norm_num at this ⊢
    linarith
  have h2 : Gauss.delta s ≤ 1 / 2 ^ 20 := by
    refine (Gauss.delta_antitone two_pos hs).trans (Gauss.delta_two_le.trans ?_)
    rw [one_div, ← rpow_natCast, ← rpow_neg (by norm_num)]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [Gauss.theta_zero_eq (by linarith), mul_assoc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have := Gauss.delta_nonneg s
  calc _ ≤ (2.50664 : ℝ) * (1 + 1 / 2 ^ 20) := by gcongr
    _ ≤ _ := by norm_num

theorem exp_le_two_pow {x : ℝ} {n : ℕ} (h : x ≤ n * 0.6931471803) : exp x ≤ 2 ^ (n : ℝ) := by
  rw [rpow_def_of_pos two_pos]
  have := log_two_gt_d9
  exact exp_le_exp.2 (h.trans (by rw [mul_comm]; gcongr))

/-- The count for all lengths up to `5740 · 2^62`, where vectors with 145 or more zero slots have no short image but 0. -/
theorem short_at (m k n a b : ℕ) (s u t : ℝ) {B : ℝ} (hB : B ≤ 5740 * 2 ^ 62) (hs : 2 ≤ s)
    (hx : (Q : ℝ) ^ k / Q ^ m ≤ 1 / 2 ^ a) (ha : 9 ≤ a) (hy : (2.50665 * s) ^ m * (Q ^ k / Q ^ m) ≤ u / 2 ^ b) (hy1 : u / 2 ^ b ≤ 1)
    (hu : u ^ 112 ≤ 2 ^ 11) (hn : (5740 * 2 ^ 62) ^ 2 / (2 * s ^ 2) ≤ n * 0.6931471803) (h1 : 10 - (a : ℝ) ≤ t)
    (h2 : 268 + (n : ℝ) - 112 * b ≤ t) : chance (ShortImage m k B) ≤ 2 ^ t := by
  have := primeQ
  obtain ⟨ψ, hψ, hr⟩ := exists_roots
  have hN : (((5740 * 2 ^ 62) ^ 2 : ℕ) : ℤ) ^ 256 < (Q : ℤ) ^ (2 * 145) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_lt]
    decide +kernel
  have e (j : ℕ) : (2 : ℝ) ^ j = 2 ^ (j : ℝ) := (rpow_natCast 2 j).symm
  have hx1 : (512 : ℝ) * (1 / 2 ^ a) ≤ 2 ^ (9 - a : ℝ) := by
    rw [rpow_sub two_pos, e a, mul_one_div]
    norm_num
  have h := short_le hψ hr m k 145 hN (by linarith) (theta_le hs) hx
    (hx1.trans (rpow_le_one_of_one_le_of_nonpos one_le_two (by rw [sub_nonpos]; exact_mod_cast ha))) hy hy1
  refine le_trans (chance_mono fun A hA => ?_) (h.trans ?_)
  · obtain ⟨ξ, h0, hξ⟩ := hA
    have := (length_le_iff _ (by positivity)).1 (hξ.trans hB)
    exact ⟨ξ, h0, by exact_mod_cast this⟩
  · have h3 : (2 : ℝ) ^ 256 * exp ((((5740 * 2 ^ 62) ^ 2 : ℕ) : ℤ) / (2 * s ^ 2)) * (u / 2 ^ b) ^ (257 - 145) ≤
        2 ^ (267 + n - 112 * b : ℝ) := by
      have h4 : exp ((((5740 * 2 ^ 62) ^ 2 : ℕ) : ℤ) / (2 * s ^ 2)) ≤ 2 ^ (n : ℝ) := exp_le_two_pow (by exact_mod_cast hn)
      have h5 : (u / 2 ^ b) ^ (257 - 145) ≤ 2 ^ (11 - 112 * b : ℝ) := by
        rw [rpow_sub two_pos, div_pow, ← pow_mul, e (b * _), show ((b * (257 - 145) : ℕ) : ℝ) = 112 * b by push_cast; ring]
        gcongr
        rw [show (11 : ℝ) = (11 : ℕ) by norm_num, ← e]
        exact hu
      have h6 : 0 ≤ (u / 2 ^ b) ^ (257 - 145) := Even.pow_nonneg (by decide) _
      calc _ ≤ (2 : ℝ) ^ ((256 : ℕ) : ℝ) * (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (11 - 112 * b : ℝ) := by rw [← e 256]; gcongr
        _ = _ := by rw [← rpow_add two_pos, ← rpow_add two_pos]; congr 1; push_cast; ring
    have h7 : (2 : ℝ) ^ t = 2 ^ (t - 1) + 2 ^ (t - 1) := by rw [rpow_sub two_pos, rpow_one]; ring
    rw [h7]
    exact add_le_add (hx1.trans (rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
      (h3.trans (rpow_le_rpow_of_exponent_le one_le_two (by linarith)))

theorem ratio_eq (k d : ℕ) : (Q : ℝ) ^ k / Q ^ (k + d) = 1 / Q ^ d := by
  have : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  rw [pow_add]; field_simp

theorem ratio_le (k d : ℕ) : (Q : ℝ) ^ k / Q ^ (k + d) ≤ 1 / 2 ^ (131 * d) := by
  rw [ratio_eq, pow_mul]
  gcongr
  norm_num [Q]

theorem short_69 {B : ℝ} (hB : B ≤ 5740 * 2 ^ 62) : chance (ShortImage 69 32 B) ≤ 2 ^ (-4800 : ℝ) :=
  short_at 69 32 5575 (131 * 37) 98 (65.3 * 2 ^ 62) 1 _ hB (by norm_num) (ratio_le 32 37) (by norm_num)
    (by rw [ratio_eq 32 37]; norm_num [Q]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem short_75 {B : ℝ} (hB : B ≤ 5740 * 2 ^ 62) : chance (ShortImage 75 35 B) ≤ 2 ^ (-2900 : ℝ) :=
  short_at 75 35 6060 (131 * 40) 83 (62.63 * 2 ^ 62) 1.07 _ hB (by norm_num) (ratio_le 35 40) (by norm_num)
    (by rw [ratio_eq 35 40]; norm_num [Q]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem noise_le {m : ℕ} (h : m ≤ 75) : noise m ≤ 638 := by
  have : (m : ℝ) ≤ 75 := by exact_mod_cast h
  rw [noise, sqrt_le_left (by norm_num)]
  nlinarith

theorem imageClaim : ImageClaim := short_69 (by
  have := noise_le (m := 69) (by norm_num)
  rw [X₀]; norm_num; linarith)

theorem classesClaim : ClassesClaim := fun c hc => by
  have h69 := noise_le (m := 69) (by norm_num)
  have h75 := noise_le (m := 75) (by norm_num)
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨short_69 (by rw [X₀]; norm_num; linarith), short_75 (by rw [X₀]; norm_num; linarith)⟩

end Glaze.Anchor
