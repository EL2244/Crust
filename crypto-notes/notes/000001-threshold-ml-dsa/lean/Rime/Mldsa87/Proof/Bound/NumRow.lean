import Rime.Mldsa87.Proof.Bound.NumTail
import Rime.Mldsa87.Proof.Figures.Rows
import Rime.Proof.Bound.NumMean
open Rime.Lemmas Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Mldsa87.Num
open Real Rime.Mldsa87.Constants
open Rime.Lemmas.RenyiNumbers (phi phi_pos rup rdn le_rup rdn_le expNeg exp_neg_le phi_le_exp)
open Rime.Lemmas.Hybrids.TN (kgT bgT phi_anti etaPlus_le)
open Rime.Lemmas.GaussianHints (gP mP dBar yOf)
open Rime.Num (c0 zneg exp_small)

def root (x : ℚ) : ℚ := (Nat.sqrt ⌊x * 2 ^ 80⌋₊ : ℚ) / 2 ^ 40
section
variable (ρ : Row)
def gQ : ℚ := 1 - 941 ^ 2 / ρ.V
def lQ : ℚ := ρ.lnMZ / ρ.Z
def sqQ : ℚ := 2 * ((ρ.off + 1) / 2 ^ 20 * ρ.nom) / ρ.Z
def bQ : ℚ := root (sqQ ρ) + 1 / 2 ^ 40
def gLo : ℚ := root (gQ ρ)
def gHi : ℚ := root (gQ ρ) + 1 / 2 ^ 40
def kLo : ℚ := rdn ((lQ ρ / bQ ρ - bQ ρ / 2) * gLo ρ)
def kHi : ℚ := rup ((lQ ρ / bQ ρ - bQ ρ / 2) * gHi ρ)
def wLo : ℚ := rdn (bQ ρ / gHi ρ)
def wHi : ℚ := rup (bQ ρ / gLo ρ)
def phiUp : ℚ := expNeg (kLo ρ ^ 2 / 2) * c0
def gUp (a : ℕ) : ℚ := phiUp ρ * bracket (kLo ρ) (kHi ρ) (a * wLo ρ) (a * wHi ρ)
def rUp (a : ℕ) : ℚ := (1 + 1 / 2 ^ 30) * (gUp ρ a + a ^ 2 / 2 ^ 113)
def Sharp : Prop := 0 < gLo ρ ∧ gLo ρ ^ 2 ≤ gQ ρ ∧ gQ ρ ≤ gHi ρ ^ 2 ∧ sqQ ρ ≤ bQ ρ ^ 2 ∧ 0 < bQ ρ ∧ 3 ≤ kLo ρ ∧ 0 ≤ wLo ρ ∧
  0 ≤ lQ ρ / bQ ρ - bQ ρ / 2 ∧ wHi ρ * (phiUp ρ * (1 / kLo ρ) ^ 2) ≤ 1 / 2 ^ 56
instance : Decidable (Sharp ρ) := by unfold Sharp; infer_instance
end
variable {ρ : Row} (r : ρ.Rejects) (n0 : 0 < ρ.nom) (h : Sharp ρ)
theorem cast_le {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
theorem M_eq : ρ.M = exp (lQ ρ : ℝ) := by simp only [lQ, Row.M]; push_cast; rfl
include r
theorem g_eq : 1 - ρ.ω ^ 2 = (gQ ρ : ℝ) := by
  simp only [gQ, Row.ω]; push_cast; rw [div_pow, sq_sqrt r.V_pos.le]
include h
omit r in
theorem ranges : ρ.bmax ≤ bQ ρ ∧ (kLo ρ : ℝ) ≤ kgT (gQ ρ) (lQ ρ) (bQ ρ) ∧ kgT (gQ ρ) (lQ ρ) (bQ ρ) ≤ kHi ρ ∧
    (wLo ρ : ℝ) ≤ bgT (gQ ρ) (bQ ρ) ∧ bgT (gQ ρ) (bQ ρ) ≤ wHi ρ ∧ phi (kgT (gQ ρ) (lQ ρ) (bQ ρ)) ≤ phiUp ρ := by
  obtain ⟨a0, a1, a2, b1, b0, k3, -, k0, -⟩ := h
  have g0 : (0 : ℝ) < gLo ρ := by exact_mod_cast a0
  have b0' : (0 : ℝ) < bQ ρ := by exact_mod_cast b0
  have lo : (gLo ρ : ℝ) ≤ √(gQ ρ) := le_sqrt_of_sq_le (by exact_mod_cast a1)
  have hi : √(gQ ρ : ℝ) ≤ gHi ρ := sqrt_le_iff.2 ⟨by simp only [gHi, gLo] at g0 ⊢; push_cast; positivity, by exact_mod_cast a2⟩
  have k0' := cast_le k0
  have e1 := cast_le (rdn_le ((lQ ρ / bQ ρ - bQ ρ / 2) * gLo ρ))
  have e2 := cast_le (le_rup ((lQ ρ / bQ ρ - bQ ρ / 2) * gHi ρ))
  have e3 := cast_le (rdn_le (bQ ρ / gHi ρ))
  have e4 := cast_le (le_rup (bQ ρ / gLo ρ))
  push_cast at k0' e1 e2 e3 e4
  have k1 : (kLo ρ : ℝ) ≤ kgT (gQ ρ) (lQ ρ) (bQ ρ) := e1.trans (mul_le_mul_of_nonneg_left lo k0')
  refine ⟨sqrt_le_iff.2 ⟨b0'.le, ?_⟩, k1, (mul_le_mul_of_nonneg_left hi k0').trans e2,
    e3.trans (div_le_div_of_nonneg_left b0'.le (g0.trans_le lo) hi), (div_le_div_of_nonneg_left b0'.le g0 lo).trans e4, ?_⟩
  · have := cast_le b1; simp only [sqQ] at this; push_cast at this; exact this
  · have k3' := cast_le k3; push_cast at k3'
    refine (phi_anti (by linarith) k1).trans ((phi_le_exp _).trans ?_)
    have := exp_neg_le (y := kLo ρ ^ 2 / 2) (by positivity); push_cast at this
    rw [neg_div, show (7978847 / 10000000 / 2 : ℝ) = (c0 : ℝ) by unfold c0; norm_num, phiUp, Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right this (by unfold c0; norm_num)
include n0
theorem gP_le (a : ℕ) : ρ.M * gP ρ.ω a ρ.M ρ.bmax ≤ gUp ρ a := by
  obtain ⟨b, k0, k1, w0, w1, p⟩ := ranges h
  have g0 : (0 : ℝ) < gQ ρ := g_eq r ▸ r.g_pos
  have k3 : (3 : ℝ) ≤ kLo ρ := by exact_mod_cast h.2.2.2.2.2.1
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have m := Renyi.Resp.gPlus_mono r.g_pos (exp_pos (ρ.lnMZ / ρ.Z)) a0 (r.bmax_pos n0) b
  have G := gPlus_le (L := lQ ρ) g0 a0 ((r.bmax_pos n0).trans_le b) (by linarith)
  have B := le_bracket (s₀ := a * wLo ρ) (s₁ := a * wHi ρ) (by exact_mod_cast (by linarith : (0 : ℝ) < kLo ρ)) k0 k1
    (mul_nonneg (Nat.cast_nonneg a) h.2.2.2.2.2.2.1) (by push_cast; exact mul_le_mul_of_nonneg_left w0 a0)
    (by push_cast; exact mul_le_mul_of_nonneg_left w1 a0)
  have z : 0 ≤ exp (lQ ρ : ℝ) * Renyi.Resp.gPlus (gQ ρ) a (bQ ρ) (Renyi.Resp.kappa (exp (lQ ρ)) (bQ ρ)) (exp (lQ ρ)) :=
    mul_nonneg (exp_pos _).le (Renyi.Resp.gPlus_nonneg g0 (exp_pos _).le _ _ _)
  have B0 := nonneg_of_mul_nonneg_right (z.trans G) (phi_pos _) |>.trans B
  refine (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_
  rw [g_eq r, show exp ((ρ.lnMZ : ℝ) / ρ.Z) = exp (lQ ρ : ℝ) from M_eq, gUp, Rat.cast_mul]
  exact G.trans ((mul_le_mul_of_nonneg_left B (phi_pos _).le).trans (mul_le_mul_of_nonneg_right p B0))
theorem mP_le : ρ.M * mP ρ.ω ρ.M ρ.bmax ≤ 1 / 2 ^ 56 := by
  obtain ⟨b, k0, -, -, w1, p⟩ := ranges h
  have g0 : (0 : ℝ) < gQ ρ := g_eq r ▸ r.g_pos
  have k3 : (3 : ℝ) ≤ kLo ρ := by exact_mod_cast h.2.2.2.2.2.1
  have b0 := (r.bmax_pos n0).trans_le b
  have m := Renyi.Resp.etaPlus_mono r.g_pos (exp_pos (ρ.lnMZ / ρ.Z)) (r.bmax_pos n0) b
  have e := etaPlus_le (L := lQ ρ) g0 b0 (k3.trans k0)
  have t := cast_le h.2.2.2.2.2.2.2.2; push_cast at t
  refine (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans ?_
  rw [g_eq r, show exp ((ρ.lnMZ : ℝ) / ρ.Z) = exp (lQ ρ : ℝ) from M_eq, mul_comm, ← le_div_iff₀ (exp_pos _)]
  refine e.trans (div_le_div_of_nonneg_right (le_trans ?_ t) (exp_pos _).le)
  have u : (kgT (gQ ρ) (lQ ρ) (bQ ρ))⁻¹ ≤ 1 / (kLo ρ : ℝ) := by rw [one_div]; exact inv_anti₀ (by linarith) k0
  have u0 : 0 ≤ (kgT (gQ ρ) (lQ ρ) (bQ ρ))⁻¹ := inv_nonneg.2 (by linarith)
  have q0 := (phi_pos (kgT (gQ ρ) (lQ ρ) (bQ ρ))).le
  exact mul_le_mul w1 (mul_le_mul p (pow_le_pow_left₀ u0 u 2) (by positivity) (q0.trans p)) (by positivity)
    ((div_nonneg b0.le (sqrt_nonneg _)).trans w1)
theorem dbar_le : ρ.dbar ≤ 1 / 2 ^ 55 := by
  have m := mP_le r n0 h; have M3 := r.M_le; have M1 := r.one_lt_M; have e := ec_le; have m0 := Row.mP_nonneg (ρ := ρ)
  have d : d0 = 1 / 2 ^ 58 := zneg 58
  have u : ρ.M * (mP ρ.ω ρ.M ρ.bmax + d0) ≤ 1 / 2 ^ 56 + 3 / 2 ^ 58 := by rw [d]; linarith
  have u0 : 0 ≤ ρ.M * (mP ρ.ω ρ.M ρ.bmax + d0) := by rw [d]; positivity
  have b : ρ.dbar = ec * (ρ.M * (mP ρ.ω ρ.M ρ.bmax + d0)) := mul_assoc ..
  rw [b]; exact (mul_le_mul e u u0 (by norm_num)).trans (by norm_num)
variable {a : ℕ} (ha : a ≤ 4096)
include ha
theorem fR_le : ρ.fR a ≤ rUp ρ a := by
  have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have b0 := (r.dbar_le (r.bmax_pos n0)).1
  have e : exp (2 * a * ρ.dbar) ≤ 1 + 2 * (1 / 2 ^ 42) :=
    exp_small ((mul_le_mul (show 2 * (a : ℝ) ≤ 2 * 4096 by linarith) (dbar_le r n0 h) b0 (by norm_num)).trans (by norm_num))
      (by norm_num) (by norm_num)
  have c : ec ≤ 1 + 1 / 2 ^ 108 := Rime.Num.ec_near
  have f : exp (2 * a * ρ.dbar) * ec ≤ 1 + 1 / 2 ^ 30 :=
    (mul_le_mul e c (by linarith [one_le_ec]) (by norm_num)).trans (by norm_num)
  have x : exp (ρ.bmax ^ 2) ≤ 1 + 2 * (1 / 64) :=
    exp_small (by nlinarith [r.bmax_le, r.bmax_pos n0]) (by norm_num) (by norm_num)
  have M1 := r.one_lt_M
  have y : ρ.M * ρ.M * exp (ρ.bmax ^ 2) ≤ 3 * 3 * (1 + 2 * (1 / 64)) :=
    mul_le_mul (mul_le_mul r.M_le r.M_le (by linarith) (by norm_num)) x (exp_pos _).le (by norm_num)
  have d : d0 = 1 / 2 ^ 58 := zneg 58
  have s : ρ.M * (a ^ 2 * d0 ^ 2 * ρ.M * exp (ρ.bmax ^ 2) / 2) ≤ a ^ 2 / 2 ^ 113 := by
    calc _ = a ^ 2 / 2 ^ 117 * (ρ.M * ρ.M * exp (ρ.bmax ^ 2)) := by rw [d]; ring
      _ ≤ a ^ 2 / 2 ^ 117 * 16 := mul_le_mul_of_nonneg_left (y.trans (by norm_num)) (by positivity)
      _ = _ := by ring
  have g0 := r.gP_nonneg a
  have t : ρ.fR a = exp (2 * a * ρ.dbar) * ec * (ρ.M * gP ρ.ω a ρ.M ρ.bmax + ρ.M * (a ^ 2 * d0 ^ 2 * ρ.M * exp (ρ.bmax ^ 2) / 2)) := by
    unfold Row.fR fR Row.dbar; rw [← ec_eq]; ring
  rw [t, rUp]; push_cast
  exact mul_le_mul f (add_le_add (gP_le r n0 h a) s) (by positivity) (by norm_num)
theorem fF_le : ρ.fF a ≤ a ^ 2 / 2 ^ 103 := by
  have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have b0 := (r.dbar_le (r.bmax_pos n0)).1
  have y : yOf eps ρ.ω ρ.M d0 ρ.bmax = 3 * eps + ec * ρ.dbar := rfl
  have y0 : 0 ≤ yOf eps ρ.ω ρ.M d0 ρ.bmax := by rw [y]; have := eps_pos; have := one_le_ec; positivity
  have y1 : yOf eps ρ.ω ρ.M d0 ρ.bmax ≤ 1.02 / 2 ^ 55 := by
    have := mul_le_mul ec_le (dbar_le r n0 h) b0 (by norm_num)
    rw [y, show eps = 1 / 2 ^ 110 from zneg 110]; norm_num at this ⊢; linarith
  have M1 := r.M_ge
  have m : max 1 (1 / (ρ.M - 1)) ≤ 128 := max_le (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have e : exp (a * (yOf eps ρ.ω ρ.M d0 ρ.bmax * max 1 (1 / (ρ.M - 1)))) ≤ 1 + 2 * (1 / 2 ^ 30) :=
    exp_small ((mul_le_mul a1 (mul_le_mul y1 m (by positivity) (by norm_num)) (by positivity) (by norm_num)).trans
      (by norm_num)) (by norm_num) (by norm_num)
  have q := mul_le_mul e (pow_le_pow_left₀ y0 y1 2) (sq_nonneg _) (by norm_num)
  unfold Row.fF fF
  rw [div_le_iff₀ (by linarith), mul_assoc]
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans ?_
  have : (0 : ℝ) ≤ a ^ 2 := sq_nonneg _
  generalize (a : ℝ) ^ 2 = x at this; norm_num; nlinarith
end Rime.Mldsa87.Num
