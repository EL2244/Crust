import Ogive.Proof.Plan.Grid
import Ogive.Proof.Integers.Exp
/-! # The relative errors of the factors of Round -/
noncomputable section
namespace Ogive.Ints.Fx
variable {γ : Grid} {κ : ℝ}

theorem rate_pos (F : Sized γ κ) : 0 < κ := by
  by_contra c
  nlinarith [not_lt.1 c, F.widths.1, sq_nonneg (γ.D : ℝ)]
theorem scale_near (F : Sized γ κ) {X : ℕ} (hX : X ≤ 2 ^ 31) : κ * X * 2 ^ 127 - 9 ≤ γ.scale X ∧ γ.scale X ≤ κ * X * 2 ^ 127 := by
  obtain ⟨a, b⟩ := shift_real (X * γ.KAP) 28
  obtain ⟨c, d⟩ := F.scale
  have hX' : (X : ℝ) ≤ 2 ^ 31 := by exact_mod_cast hX
  have X0 : (0 : ℝ) ≤ X := by positivity
  rw [Nat.cast_mul] at a b
  have c' := mul_le_mul_of_nonneg_left c X0
  have d' := mul_le_mul_of_nonneg_left d X0
  unfold Grid.scale
  constructor <;> linarith
/-- The argument of Exp lies near the true one. -/
theorem argument (F : Sized γ κ) {X : ℕ} (hX : X ≤ 2 ^ 31) (r : ℕ) {s : ℕ} (hs : s ≤ 5) :
    |2 ^ s * ((γ.scale X >>> r : ℕ) : ℝ) / 2 ^ 127 - 2 ^ s / 2 ^ r * (κ * X)| ≤ 1 / 2 ^ 110 := by
  obtain ⟨a, b⟩ := shift_real (γ.scale X) r
  obtain ⟨c, d⟩ := scale_near F hX
  have p : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have c' : κ * X * 2 ^ 127 / 2 ^ r - 9 ≤ γ.scale X / 2 ^ r := by
    refine le_trans ?_ (div_le_div_of_nonneg_right c (by positivity))
    rw [sub_div]; linarith [div_le_self (show (0 : ℝ) ≤ 9 by norm_num) p]
  have d' : (γ.scale X : ℝ) / 2 ^ r ≤ κ * X * 2 ^ 127 / 2 ^ r := div_le_div_of_nonneg_right d (by positivity)
  have e : 2 ^ s * ((γ.scale X >>> r : ℕ) : ℝ) / 2 ^ 127 - 2 ^ s / 2 ^ r * (κ * X) =
      2 ^ s / 2 ^ 127 * ((γ.scale X >>> r : ℕ) - κ * X * 2 ^ 127 / 2 ^ r) := by field_simp
  have u : (2 : ℝ) ^ s ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hs
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ (2 : ℝ) ^ 5 / 2 ^ 127 * 10 := by gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩
    _ ≤ _ := by norm_num
theorem exp_neg_ten : (1 : ℝ) / 2 ^ 15 ≤ Real.exp (-10) := by
  have : Real.exp 10 ≤ 2 ^ 15 := by
    rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans (by norm_num)
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) this
/-- A relative error of k units of 2^-80. -/
abbrev Units (k v : ℕ) (t : ℝ) : Prop := Rel (k / 2 ^ 80) v t
/-- A product of two exponentials, the first with a factor. -/
theorem Units.times {k j : ℕ} {c u v : ℝ} {a b : ℕ} (h : Units k a (c * Real.exp u)) (h' : Units j b (Real.exp v))
    (hc : 1 / 4 ≤ c) (huv : -10 ≤ u + v) (hk : k ≤ 100 := by norm_num) (hj : j ≤ 100 := by norm_num) :
    Units (k + j + 1) (Ogive.mul a b) (c * Real.exp (u + v)) := by
  have k0 : (0 : ℝ) ≤ k := by positivity
  have k3 : (k : ℝ) ≤ 100 := by exact_mod_cast hk
  have j0 : (0 : ℝ) ≤ j := by positivity
  have j3 : (j : ℝ) ≤ 100 := by exact_mod_cast hj
  have big : 1 / 2 ^ 20 ≤ c * Real.exp u * Real.exp v := by
    rw [mul_assoc, ← Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul hc (exp_neg_ten.trans (Real.exp_le_exp.2 huv)) (by positivity) (by linarith))
  have := Rel.mul h h' (by positivity) (Real.exp_pos _).le ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ big
  rw [mul_assoc, ← Real.exp_add] at this
  refine this.mono (by positivity) ?_
  push_cast; linarith
theorem Units.first {k v : ℕ} {u : ℝ} (h : Units k v (Real.exp u)) : Units k v (1 * Real.exp u) := by rwa [one_mul]
theorem Units.last {k j v : ℕ} {t t' : ℝ} (h : Units k v t) (hk : k ≤ j) (e : t = t') (ht : 0 ≤ t') : Units j v t' :=
  (Rel.congr h e).mono ht (by gcongr)

variable (F : Sized γ κ)
include F
theorem height_ge : (1 : ℝ) / 4 ≤ γ.c / 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, c, -⟩ := F.sizes
  have c' : (2 : ℝ) ^ 63 ≤ γ.c := by exact_mod_cast c
  rw [le_div_iff₀ (by positivity)]; linarith
theorem square_le {t : ℝ} (ht : |t| ≤ γ.D + 2) : κ * t ^ 2 ≤ 1.28 ∧ |κ * (γ.D * t)| ≤ 1.28 ∧ κ * γ.D ^ 2 ≤ 1.28 := by
  have k := (rate_pos F).le
  have D0 : (0 : ℝ) ≤ γ.D := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> refine le_trans ?_ F.widths.2.1
  · exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2) k
  · rw [abs_mul, abs_mul, abs_of_nonneg k, abs_of_nonneg D0, sq]; gcongr; linarith
  · gcongr; linarith
theorem square_nat {t : ℕ} (ht : t ≤ γ.D + 2) : t ^ 2 ≤ 2 ^ 31 ∧ γ.D * t ≤ 2 ^ 31 := by
  obtain ⟨-, -, -, -, c, -⟩ := F.sizes
  have : t ≤ 2 ^ 15 + 1 := by omega
  exact ⟨(Nat.pow_le_pow_left this 2).trans (by norm_num), (Nat.mul_le_mul c.le this).trans (by norm_num)⟩
/-- Exp on a scaled number. -/
theorem scaled_near {X r s n k : ℕ} {b y : ℝ} (hX : X ≤ 2 ^ 31) (hs : s ≤ 5) (m : (s, n, b, k) ∈ forms)
    (hy : y = 2 ^ s / 2 ^ r * (κ * X)) (hb : y ≤ b) :
    Units k (Exp (γ.scale X >>> r) s n).1 (Real.exp y) ∧ Units k (Exp (γ.scale X >>> r) s n).2 (Real.exp (-y)) :=
  exp_near m hb (hy ▸ argument F hX r hs)
theorem signed_near {X : ℤ} {r s n k : ℕ} {b y : ℝ} (hX : X.natAbs ≤ 2 ^ 31) (hs : s ≤ 5) (m : (s, n, b, k) ∈ forms)
    (hy : y = 2 ^ s / 2 ^ r * (κ * X)) (hb : |y| ≤ b) :
    Units k (γ.signed X r s n).1 (Real.exp y) ∧ Units k (γ.signed X r s n).2 (Real.exp (-y)) := by
  have k := rate_pos F
  have a : |y| = 2 ^ s / 2 ^ r * (κ * X.natAbs) := by
    rw [hy, abs_mul, abs_mul, abs_of_pos k, abs_of_pos (by positivity), Nat.cast_natAbs, Int.cast_abs]
  have := scaled_near F hX hs m a hb
  unfold Grid.signed
  dsimp only
  split_ifs with c
  · have c' : (X : ℝ) ≤ 0 := by exact_mod_cast c.le
    have : y ≤ 0 := by rw [hy]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos k.le c')
    simp only [abs_of_nonpos this, neg_neg] at *
    exact ⟨‹_ ∧ _›.2, ‹_ ∧ _›.1⟩
  · have c' : (0 : ℝ) ≤ X := by exact_mod_cast not_lt.1 c
    rwa [abs_of_nonneg (by rw [hy]; positivity)] at this
theorem gam_near : Units 1 γ.gam (Real.exp (-(2 * κ * γ.D ^ 2))) :=
  (scaled_near F (r := 4) (s := 5) (n := 7) (b := 2.56) (square_nat F (Nat.le_add_right _ _)).1 le_rfl (by simp [forms]) (by push_cast; ring)
    (by linarith [(square_le F (t := 0) (by simp; positivity)).2.2])).2
theorem lam_near : Units 1 γ.lam (Real.exp (-(2 * κ * γ.D))) := by
  have k := (rate_pos F).le
  refine (scaled_near F (X := 2 * γ.D) (r := 0) (s := 0) (n := 7) (b := 1 / 2 ^ 9) ?_ (by norm_num) (by simp [forms]) (by push_cast; ring)
    (le_trans ?_ F.widths.2.2.1)).2
  · have := F.sizes.2.2.2.2.1; omega
  · have : (0 : ℝ) ≤ κ * (2 * γ.h * γ.D + 3) := by positivity
    nlinarith
theorem c0_near : Units 2 γ.c0 (γ.c / 2 ^ 64 * Real.exp (0 + -(κ * γ.D ^ 2 / 4))) := by
  refine Units.times (k := 0) ?_ (scaled_near F (r := 6) (s := 4) (n := 7) (k := 1) (b := 0.32) (y := κ * γ.D ^ 2 / 4)
    (square_nat F (Nat.le_add_right _ _)).1 (by norm_num) (by simp [forms]) (by push_cast; ring) ?_).2 (height_ge F) ?_
  · simp [Rel]; ring
  all_goals linarith [(square_le F (t := 0) (by simp; positivity)).2.2]
end Ogive.Ints.Fx
