import Nunatak.Band.Proof.Mean.RunsPhi
import Nunatak.Band.Proof.Mean.RunsDir
import Nunatak.Band.Proof.Mean.One
/-! # Rational bounds on the squared envelopes over an interval of sizes

On the sizes from `a` to `b`, each modulus of a window is at most `dirB W a b`, and the mean character of the points in two
intervals is at most `twoWinB W a`. The squared envelopes combine these with nonnegative weights, so the same combination of
the rational bounds bounds them. The larger modulus in the last cell is at most that of `W` values plus `1/(W + 1)`. -/
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows

/-- The bound on the mean squared modulus over the lengths of the nonce's window, on the sizes `a` to `b`. -/
def lenZ2B (a b : ℕ) : ℚ := (1 - 253953 / 8380417) * dirB 32768 a b ^ 2 +
  253953 / 8380417 * (dirB 31744 a b + 1 / 31745) ^ 2
/-- The same for the commitment's window. -/
def lenR2B (a b : ℕ) : ℚ := (1 - 122881 / 8380417) * dirB 8192 a b ^ 2 +
  122881 / 8380417 * (dirB 7680 a b + 1 / 7681) ^ 2
/-- The bound on the squared envelope of the nonce in an opened view, with the weights `th` and `th3`. -/
def zB (th th3 : ℚ) (a b : ℕ) : ℚ :=
  (1 - th) * lenZ2B a b + th * (1 - th3) * (dirB 8 a b ^ 2 + 1 / 8380417) + th * th3
/-- The bound on the squared envelope of the commitment in an opened view. -/
def rB (th th3 : ℚ) (a b : ℕ) : ℚ :=
  (1 - th) * lenR2B a b + th * (1 - th3) * (dirB 4 a b ^ 2 + 1 / 8380417) + th * th3
/-- The bound on the squared envelope of the nonce in a stopped view. -/
def zsB (a b : ℕ) : ℚ := min 1 (lenZ2B a b + 262143 / 8380417 * twoWinB 31744 a ^ 2)
/-- The bound on the squared envelope of the commitment in a stopped view. -/
def rsB (th : ℚ) (a b : ℕ) : ℚ := (1 - th) * lenR2B a b + th

section
variable {x : Fq} {a b : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs) (hb : x.valMinAbs.natAbs ≤ b)
include a0 ha hb

theorem sq_dir_le {W : ℕ} (W0 : 0 < W) (hW : W ≤ q) : dir W x ^ 2 ≤ (dirB W a b : ℝ) ^ 2 :=
  pow_le_pow_left₀ (dir_nonneg W x) (dir_le_dirB W0 hW a0 ha hb) 2

theorem sq_last_le {W : ℕ} (W0 : 0 < W) (hW : W + 1 ≤ q) :
    max (dir W x) (dir (W + 1) x) ^ 2 ≤ ((dirB W a b : ℝ) + 1 / (W + 1)) ^ 2 := by
  have d := dir_le_dirB W0 (by omega) a0 ha hb
  have c0 : (0 : ℝ) ≤ 1 / (W + 1) := by positivity
  refine pow_le_pow_left₀ (le_max_of_le_left (dir_nonneg W x)) (max_le (by linarith) ?_) 2
  exact (dir_succ_le W0 hW x).trans (by linarith)

theorem lenZ2_le : Env.lenZ2 x ≤ lenZ2B a b := by
  have d1 := sq_dir_le a0 ha hb (W := 32768) (by norm_num) (by norm_num [q])
  have d2 := sq_last_le a0 ha hb (W := 31744) (by norm_num) (by norm_num [q])
  have hl : Env.lastZ = 253953 / 8380417 := by norm_num [Env.lastZ, q]
  simp only [Env.lenZ2, Env.dirLZ, lenZ2B, hl]
  push_cast
  norm_num at d2 ⊢
  have l0 : (0 : ℝ) ≤ 253953 / 8380417 := by norm_num
  have := mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ 1 - 253953 / 8380417 by norm_num)
  have := mul_le_mul_of_nonneg_left d2 l0
  linarith

theorem lenR2_le : Env.lenR2 x ≤ lenR2B a b := by
  have d1 := sq_dir_le a0 ha hb (W := 8192) (by norm_num) (by norm_num [q])
  have d2 := sq_last_le a0 ha hb (W := 7680) (by norm_num) (by norm_num [q])
  have hl : Env.lastR = 122881 / 8380417 := by norm_num [Env.lastR, q]
  simp only [Env.lenR2, Env.dirLR, lenR2B, hl]
  push_cast
  norm_num at d2 ⊢
  have l0 : (0 : ℝ) ≤ 122881 / 8380417 := by norm_num
  have := mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ 1 - 122881 / 8380417 by norm_num)
  have := mul_le_mul_of_nonneg_left d2 l0
  linarith

end

theorem nsqZ_le_sqZ {w : Env.Weights} (h : w.Ok) (x : Fq) : nsqZ w x ≤ Env.sqZ w x := by
  have p := topZ_pos h
  have s := (shape_nsqZ h).2 x
  have t1 : 1 ≤ topZ w := by
    obtain ⟨t0, t1, s0, s1, -⟩ := h
    unfold topZ
    have : 0 ≤ w.th * (1 - w.th3) / q := div_nonneg (by nlinarith) (by positivity)
    linarith
  have e : Env.sqZ w x = nsqZ w x * topZ w := by rw [nsqZ, div_mul_cancel₀ _ p.ne']
  rw [e]
  exact le_mul_of_one_le_right s.1 t1

theorem nsqR_le_sqR {w : Env.Weights} (h : w.Ok) (x : Fq) : nsqR w x ≤ Env.sqR w x := by
  have p := topR_pos h
  have s := (shape_nsqR h).2 x
  have t1 : 1 ≤ topR w := by
    obtain ⟨-, -, -, -, t0, t1, s0, s1, -⟩ := h
    unfold topR
    have : 0 ≤ w.th' * (1 - w.th3') / q := div_nonneg (by nlinarith) (by positivity)
    linarith
  have e : Env.sqR w x = nsqR w x * topR w := by rw [nsqR, div_mul_cancel₀ _ p.ne']
  rw [e]
  exact le_mul_of_one_le_right s.1 t1

theorem nsqZ_le_zB {w : Env.Weights} (h : w.Ok) {th th3 : ℚ} (e1 : w.th = th) (e2 : w.th3 = th3) :
    ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → nsqZ w x ≤ zB th th3 a b := by
  intro x a b a0 ha hb
  have s := nsqZ_le_sqZ h x
  obtain ⟨t0, t1, s0, s1, -⟩ := h
  rw [e1] at t0 t1
  rw [e2] at s0 s1
  have l := lenZ2_le a0 ha hb
  have d := sq_dir_le a0 ha hb (W := 8) (by norm_num) (by norm_num [q])
  have hq : (1 : ℝ) / q = 1 / 8380417 := by norm_num [q]
  refine s.trans ?_
  simp only [Env.sqZ, zB, e1, e2, hq]
  push_cast
  have := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 1 - th by linarith)
  have := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ th * (1 - th3) by nlinarith)
  nlinarith

theorem nsqR_le_rB {w : Env.Weights} (h : w.Ok) {th th3 : ℚ} (e1 : w.th' = th) (e2 : w.th3' = th3) :
    ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → nsqR w x ≤ rB th th3 a b := by
  intro x a b a0 ha hb
  have s := nsqR_le_sqR h x
  obtain ⟨-, -, -, -, t0, t1, s0, s1, -⟩ := h
  rw [e1] at t0 t1
  rw [e2] at s0 s1
  have l := lenR2_le a0 ha hb
  have d := sq_dir_le a0 ha hb (W := 4) (by norm_num) (by norm_num [q])
  have hq : (1 : ℝ) / q = 1 / 8380417 := by norm_num [q]
  refine s.trans ?_
  simp only [Env.sqR, rB, e1, e2, hq]
  push_cast
  have := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 1 - th by linarith)
  have := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ th * (1 - th3) by nlinarith)
  nlinarith

theorem sqZs_le_zsB :
    ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → Env.sqZs x ≤ zsB a b := by
  intro x a b a0 ha hb
  have l := lenZ2_le a0 ha hb
  have t := pow_le_pow_left₀ (twoWin_mem 31744 x).1 (twoWin_le (W := 31744) (by norm_num) a0 ha) 2
  have hc : Env.crossZ = 262143 / 8380417 := by norm_num [Env.crossZ, q]
  simp only [Env.sqZs, zsB, hc]
  push_cast
  refine min_le_min le_rfl ?_
  have := mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ 262143 / 8380417 by norm_num)
  linarith

theorem sqRs_le_rsB {th : ℚ} (t1 : (th : ℝ) ≤ 1) :
    ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → Env.sqRs th x ≤ rsB th a b := by
  intro x a b a0 ha hb
  have l := lenR2_le a0 ha hb
  simp only [Env.sqRs, rsB]
  push_cast
  have := mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ 1 - th by linarith)
  linarith

end Nunatak.Band.Mean
