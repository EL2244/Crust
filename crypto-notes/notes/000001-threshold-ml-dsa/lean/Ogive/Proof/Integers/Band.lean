import RimeCapped.Proof.Basics
import Common.Tools.Renyi
/-! # From bounds on masses to the divergence -/
noncomputable section
namespace Ogive.Ints.Band
open Classical Finset Common
open RimeCapped (tsum_option none_add_tsum tsum_some_le_one)
open scoped ENNReal

theorem pow_le_second {t κ : ℝ} (t0 : 0 ≤ t) (ht : t ≤ κ) (hκ : 1 ≤ κ) :
    ∀ n : ℕ, t ^ n ≤ 1 + n * (t - 1) + n * (n - 1) / 2 * (t - 1) ^ 2 * κ ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := pow_le_second t0 ht hκ (n + 1)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k1 : 1 ≤ κ ^ (n + 2) := one_le_pow₀ hκ
    have b0 : 0 ≤ ((n : ℝ) + 1) * n / 2 * (t - 1) ^ 2 * κ ^ (n + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left ih t0
    have h2 := mul_le_mul_of_nonneg_right ht b0
    have h3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ ((n : ℝ) + 1) * (t - 1) ^ 2)
    push_cast at h1 ⊢
    rw [pow_succ t (n + 1), pow_succ κ (n + 1)] at *
    nlinarith
/-- A power near 1, up to its term of second order. -/
theorem pow_le_band {t d : ℝ} {n : ℕ} (t0 : 0 ≤ t) (d0 : 0 ≤ d) (hi : t ≤ 1 + d) (hd : n * d ≤ 1 / 2) :
    t ^ n ≤ 1 + n * (max t (1 - d) - 1) + n ^ 2 * d ^ 2 := by
  have m0 : t ≤ max t (1 - d) := le_max_left _ _
  have m1 : max t (1 - d) ≤ 1 + d := max_le hi (by linarith)
  have m2 : 1 - d ≤ max t (1 - d) := le_max_right _ _
  generalize max t (1 - d) = m at *
  have k : (1 + d) ^ n ≤ 2 :=
    calc (1 + d) ^ n ≤ Real.exp d ^ n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp d]) _
      _ = Real.exp (n * d) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hd
      _ ≤ 2 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have s : (m - 1) ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have g : (n : ℝ) * (n - 1) / 2 * (m - 1) ^ 2 * (1 + d) ^ n ≤ n ^ 2 / 2 * d ^ 2 * 2 :=
    mul_le_mul (mul_le_mul (by nlinarith) s (sq_nonneg _) (by positivity)) k (by positivity) (by positivity)
  have f := pow_le_second (t0.trans m0) m1 (by linarith) n
  linarith [pow_le_pow_left₀ t0 m0 n]
/-- A term of the sum in real numbers. -/
theorem term_eq (n : ℕ) {t Q : ℝ} (t0 : 0 ≤ t) (Q0 : 0 < Q) :
    ENNReal.ofReal (t * Q) ^ (n : ℝ) * ENNReal.ofReal Q ^ (1 - (n : ℝ)) = .ofReal (t ^ n * Q) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (Nat.cast_nonneg n), ENNReal.ofReal_rpow_of_pos Q0,
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow t0 Q0.le, Real.rpow_natCast t, mul_assoc, ← Real.rpow_add Q0]
  simp
/-- Masses within the relative errors d, and from below the further errors u. -/
theorem renyi_le_band {γ : Type} (p r : PMF γ) {n : ℕ} (hn : n ≠ 0) (d u : γ → ℝ) (d0 : ∀ x, 0 ≤ d x) (u0 : ∀ x, 0 ≤ u x)
    (hd : ∀ x, n * d x ≤ 1 / 2) (hi : ∀ x, (p x).toReal ≤ (r x).toReal * (1 + d x))
    (lo : ∀ x, (r x).toReal * (1 - d x) - u x ≤ (p x).toReal) :
    renyi n p r ≤ 1 + ∑' x, (.ofReal (n ^ 2 * d x ^ 2) * r x + n * .ofReal (u x)) := by
  have point (x : γ) : p x ^ (n : ℝ) * r x ^ (1 - (n : ℝ)) + n * r x ≤
      n * p x + (r x + (.ofReal (n ^ 2 * d x ^ 2) * r x + n * .ofReal (u x))) := by
    have a := hi x; have b := lo x
    obtain ⟨P, P0, eP⟩ : ∃ P : ℝ, 0 ≤ P ∧ p x = .ofReal P := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm⟩
    rw [eP, ENNReal.toReal_ofReal P0] at a b
    by_cases z : r x = 0
    · rw [z, ENNReal.toReal_zero, zero_mul] at a
      simp [eP, z, hn, a.antisymm P0]
    obtain ⟨Q, Q0, eQ⟩ : ∃ Q : ℝ, 0 < Q ∧ r x = .ofReal Q :=
      ⟨_, ENNReal.toReal_pos z (r.apply_ne_top x), (ENNReal.ofReal_toReal (r.apply_ne_top x)).symm⟩
    rw [eQ, ENNReal.toReal_ofReal Q0.le] at a b
    obtain ⟨t, rfl⟩ : ∃ t, P = t * Q := ⟨P / Q, by field_simp⟩
    have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left P0 Q0
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := u0 x
    rw [eP, eQ, term_eq n t0 Q0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n0, ← ENNReal.ofReal_mul n0, ← ENNReal.ofReal_mul n0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f := mul_le_mul_of_nonneg_right (pow_le_band t0 (d0 x) (le_of_mul_le_mul_right (by linarith) Q0) (hd x)) Q0.le
    have m : max t (1 - d x) * Q ≤ t * Q + u x := by
      rw [max_mul_of_nonneg _ _ Q0.le]; exact max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left m n0]
  have s := ENNReal.tsum_le_tsum point
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    p.tsum_coe, r.tsum_coe, mul_one, add_comm (n : ℝ≥0∞), ← renyi_eq_sum] at s
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top n)).1 s
/-- The masses of none differ by no more than the sums of the other masses. -/
theorem none_le {β : Type} {p r : PMF (Option β)} {e : ℝ} (e0 : 0 ≤ e) (h : ∑' b, r (some b) ≤ ∑' b, p (some b) + .ofReal e) :
    (p none).toReal ≤ (r none).toReal + e := by
  refine toReal_le_add_ofReal (r.apply_ne_top _) e0 ?_
  have t : ∑' b, p (some b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_some_le_one p)
  refine (ENNReal.add_le_add_iff_right t).1 ?_
  rw [none_add_tsum, ← none_add_tsum r, add_assoc, add_comm (ENNReal.ofReal e)]
  exact add_le_add_right h _

/-- Masses within 2^-70 and 2^-111 on at most 18 points, little mass elsewhere, and a spare mass of 2^-21. -/
theorem band {β : Type} (p r : PMF (Option β)) (S : Finset β) (hS : #S ≤ 18)
    (hi : ∀ b, p (some b) ≤ .ofReal (1 + 1 / 2 ^ 70) * r (some b))
    (lo : ∀ b ∈ S, (r (some b)).toReal * (1 - 1 / 2 ^ 70) - 1 / 2 ^ 111 ≤ (p (some b)).toReal)
    (tail : (∑' b, if b ∈ S then 0 else r (some b)) ≤ .ofReal (1 / 2 ^ 104)) (spare : .ofReal (1 / 2 ^ 21) ≤ r none) :
    renyi (2 ^ 14) p r ≤ .ofReal (1 + (2 ^ 14 - 1) * (1 / 2 ^ 103)) := by
  let u (b : β) : ℝ := if b ∈ S then 1 / 2 ^ 111 else (r (some b)).toReal
  have u0 (b) : 0 ≤ u b := by simp only [u]; split_ifs <;> positivity
  have hu : ∑' b, ENNReal.ofReal (u b) ≤ .ofReal (18 / 2 ^ 111 + 1 / 2 ^ 104) := by
    have e (b) : ENNReal.ofReal (u b) = (if b ∈ S then .ofReal (1 / 2 ^ 111) else 0) + if b ∈ S then 0 else r (some b) := by
      simp only [u]; split_ifs
      · rw [add_zero]
      · rw [zero_add, ENNReal.ofReal_toReal (r.apply_ne_top _)]
    rw [tsum_congr e, ENNReal.tsum_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ tail
    rw [tsum_eq_sum (s := S) fun b hb => if_neg hb, sum_congr rfl fun b hb => if_pos hb, sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have : (#S : ℝ) ≤ 18 := by exact_mod_cast hS
    exact ENNReal.ofReal_le_ofReal (by rw [mul_one_div]; gcongr)
  have hi' (b) : (p (some b)).toReal ≤ (r (some b)).toReal * (1 + 1 / 2 ^ 70) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (r.apply_ne_top _)) (hi b)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm] at this
  have lo' (b) : (r (some b)).toReal * (1 - 1 / 2 ^ 70) - u b ≤ (p (some b)).toReal := by
    simp only [u]; split_ifs with c
    · exact lo b c
    · nlinarith [ENNReal.toReal_nonneg (a := r (some b)), ENNReal.toReal_nonneg (a := p (some b))]
  have small (c : ℝ≥0∞) : ∑' b, c * r (some b) ≤ c := by
    rw [ENNReal.tsum_mul_left]; exact mul_le_of_le_one_right' (tsum_some_le_one r)
  have up : (p none).toReal ≤ (r none).toReal + (1 / 2 ^ 70 + (18 / 2 ^ 111 + 1 / 2 ^ 104)) := by
    refine none_le (by positivity) ?_
    have pt (b) : r (some b) ≤ p (some b) + (.ofReal (1 / 2 ^ 70) * r (some b) + .ofReal (u b)) := by
      rw [← ENNReal.ofReal_toReal (r.apply_ne_top (some b)), ← ENNReal.ofReal_toReal (p.apply_ne_top (some b)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (u0 b),
        ← ENNReal.ofReal_add (by positivity) (add_nonneg (by positivity) (u0 b))]
      exact ENNReal.ofReal_le_ofReal (by linarith [lo' b])
    refine (ENNReal.tsum_le_tsum pt).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add_right (add_le_add (small _) hu) _
  have down : (r none).toReal ≤ (p none).toReal + 1 / 2 ^ 70 := by
    refine none_le (by positivity) ((ENNReal.tsum_le_tsum hi).trans ?_)
    simp only [ENNReal.ofReal_add zero_le_one (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 70), ENNReal.ofReal_one, add_mul, one_mul,
      ENNReal.tsum_add]
    exact add_le_add_right (small _) _
  obtain ⟨R, hR, eR⟩ : ∃ R : ℝ, 1 / 2 ^ 21 ≤ R ∧ r none = .ofReal R :=
    ⟨_, (ENNReal.ofReal_le_iff_le_toReal (r.apply_ne_top _)).1 spare, (ENNReal.ofReal_toReal (r.apply_ne_top _)).symm⟩
  have R0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / 2 ^ 70 + (18 / 2 ^ 111 + 1 / 2 ^ 104) := ⟨_, rfl⟩
  rw [← hB] at up
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have q : B / R ≤ B * 2 ^ 21 := by rw [div_le_iff₀ R0]; nlinarith
  have eB : R * (B / R) = B := by field_simp
  have key := renyi_le_band p r (n := 16384) (by norm_num) (·.elim (B / R) fun _ => 1 / 2 ^ 70) (·.elim 0 u)
    (by rintro (_ | b) <;> simp only [Option.elim] <;> positivity) (by rintro (_ | b); exacts [le_rfl, u0 b])
    (by
      rintro (_ | b) <;> simp only [Option.elim]
      · rw [hB] at q ⊢; push_cast; norm_num at q ⊢; linarith
      · norm_num)
    (by
      rintro (_ | b); swap; · exact hi' b
      rw [eR, ENNReal.toReal_ofReal R0.le] at up ⊢; simp only [Option.elim]; rw [mul_add, eB, mul_one]; exact up)
    (by
      rintro (_ | b); swap; · exact lo' b
      rw [eR, ENNReal.toReal_ofReal R0.le] at down ⊢; simp only [Option.elim]
      have : (1 : ℝ) / 2 ^ 70 ≤ B := hB ▸ le_add_of_nonneg_right (by positivity)
      rw [mul_sub, eB, mul_one, sub_zero, sub_le_iff_le_add]; exact down.trans (add_le_add_right this _))
  rw [show (2 ^ 14 : ℝ) = ((16384 : ℕ) : ℝ) by norm_num]
  refine key.trans ?_
  rw [tsum_option, ENNReal.tsum_add, ENNReal.tsum_mul_left (a := ((16384 : ℕ) : ℝ≥0∞))]
  simp only [Option.elim, ENNReal.ofReal_zero, mul_zero, add_zero]
  have e1 : ENNReal.ofReal (((16384 : ℕ) : ℝ) ^ 2 * (B / R) ^ 2) * r none ≤ .ofReal (16384 ^ 2 * (B * (B * 2 ^ 21))) := by
    rw [eR, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, show (B / R) ^ 2 * R = B * (B / R) by field_simp]
    push_cast; gcongr
  refine (add_le_add_right (add_le_add e1 (add_le_add (small _) (mul_le_mul_right hu _))) _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by rw [hB]; norm_num)
end Ogive.Ints.Band
