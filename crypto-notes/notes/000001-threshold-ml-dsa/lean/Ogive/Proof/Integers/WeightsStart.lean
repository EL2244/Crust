import Ogive.Proof.Integers.WeightsExp
/-! # The first weight and ratio of a side, and the factors of the long gap -/
noncomputable section
namespace Ogive.Ints.Fx
variable {γ : Grid} {κ : ℝ} (F : Sized γ κ)
include F

/-- For a factor m near exp(-κ D t/2), the first point lies at the distance Y = (D + t)/2. -/
theorem start_near {n m : ℕ} {t Y : ℝ} (hn : n ≤ γ.D + 2) (ht : |t| = n) (hY : t = 2 * Y - γ.D)
    (hm : Units 1 m (Real.exp (-(κ * (γ.D * t) / 2)))) :
    Units 80 (mul (mul γ.c0 (Exp (γ.scale (n ^ 2) >>> 6) 4 4).2) m) (γ.c / 2 ^ 64 * Real.exp (-κ * Y ^ 2)) ∧
    Units 5 (mul (mul γ.gam m) m) (Real.exp (-κ * (2 * Y * γ.D + γ.D ^ 2))) := by
  have hn' : |t| ≤ γ.D + 2 := by rw [ht]; exact_mod_cast hn
  obtain ⟨a, b, c⟩ := square_le F hn'
  obtain ⟨b1, b2⟩ := abs_le.1 b
  have c4 := height_ge F
  have e : (n : ℝ) ^ 2 = t ^ 2 := by rw [← ht, sq_abs]
  have S := (scaled_near F (r := 6) (s := 4) (n := 4) (k := 75) (b := 0.32) (y := κ * t ^ 2 / 4) (square_nat F hn).1 (by norm_num)
    (by simp [forms]) (by push_cast; rw [e]; ring) (by linarith)).2
  constructor
  · refine (((c0_near F).times S c4 (by linarith)).times hm c4 (by linarith)).last le_rfl ?_ (by positivity)
    rw [hY]; congr 2; ring
  · refine (((gam_near F).first.times hm (by norm_num) (by linarith)).times hm (by norm_num) (by linarith)).last le_rfl ?_ (by positivity)
    rw [hY, one_mul]; congr 1; ring
/-- The factors of the long gap, where Y is the distance of the first point beyond it without the gap. -/
theorem gap_near {Y : ℤ} (lo : -1 ≤ Y) (hi : Y ≤ (γ.h + 1) * γ.D + 1) {τ : ℝ} (hτ : τ = κ * (2 * Y + 1)) :
    let T := γ.signed (2 * Y + 1) 0 0 3
    Units 1 T.2 (Real.exp (-τ)) ∧ Units 5 (mul γ.gam T.2) (Real.exp (-(2 * κ * γ.D ^ 2)) * Real.exp (-τ)) ∧
    Units 5 (mul (mul γ.gam γ.lam) T.1) (Real.exp (-(2 * κ * γ.D ^ 2)) * Real.exp (-(2 * κ * γ.D)) * Real.exp τ) := by
  intro T
  have k := (rate_pos F).le
  obtain ⟨-, h9, -, -, D15, -⟩ := F.sizes
  have hD : (γ.h + 1) * γ.D ≤ 10 * 2 ^ 15 := Nat.mul_le_mul (by omega) D15.le
  have a : |2 * Y + 1| ≤ 2 * (γ.h + 1) * γ.D + 3 := by
    have : (0 : ℤ) ≤ (γ.h + 1) * γ.D := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have n : (2 * Y + 1).natAbs ≤ 2 ^ 31 := by
    have hD' : ((γ.h + 1) * γ.D : ℤ) ≤ 10 * 2 ^ 15 := by exact_mod_cast hD
    omega
  have b : |τ| ≤ 1 / 2 ^ 9 := by
    have a' : |(2 * Y + 1 : ℝ)| ≤ 2 * (γ.h + 1) * γ.D + 3 := by exact_mod_cast a
    refine le_trans ?_ F.widths.2.2.1
    rw [hτ, abs_mul, abs_of_nonneg k]; gcongr
  obtain ⟨p, m⟩ := signed_near F (r := 0) (s := 0) (n := 3) (k := 1) (b := 1 / 2 ^ 9) n (by norm_num) (by simp [forms])
    (by rw [hτ]; push_cast; ring) b
  obtain ⟨b1, b2⟩ := abs_le.1 b
  obtain ⟨-, c, d⟩ := square_le F (t := 2) (by rw [abs_two]; exact le_add_of_nonneg_left (by positivity))
  have c2 := (abs_le.1 c).2
  refine ⟨m, ((gam_near F).first.times m (by norm_num) (by linarith)).last (by norm_num) ?_ (by positivity),
    (((gam_near F).first.times (lam_near F) (by norm_num) (by linarith)).times p (by norm_num) (by linarith)).last le_rfl ?_ (by positivity)⟩
  all_goals simp only [one_mul, Real.exp_add]
end Ogive.Ints.Fx
