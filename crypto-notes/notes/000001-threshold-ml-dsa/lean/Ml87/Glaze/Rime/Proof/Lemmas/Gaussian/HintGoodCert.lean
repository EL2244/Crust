import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hybrids.Rg2CDefs
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodCert`, cut to what is used here, with no constant changed.
open Common

open scoped BigOperators ENNReal
open Real Finset Matrix

namespace Rime.Lemmas.GaussianHints.Good
open Common (Fq)
open Common.Smoothing (Rq)
open Common.Smoothing (th dualVar)
open Rime.Lemmas.Smoothing (SJ IJ WJ)
open Common.Smoothing (theta)

structure Row where
  tag : ℕ
  m : ℕ
  ep : ℕ
  tn : ℕ
  n : ℕ

instance : Inhabited Row := ⟨⟨0, 0, 0, 0, 0⟩⟩

def Row.val (N : ℕ) (r : Row) : ℚ := 1 + (r.m : ℚ) * 2 ^ r.ep / 2 ^ N
def bnd (N : ℕ) (L : List Row) (d : ℕ) : ℚ := (L.getD d default).val N
def rho : ℚ := 9061039 / 8000000
def Row.T (r : Row) : ℚ := (r.tn : ℚ) / 64
def Row.okE (r : Row) (U : ℚ) (j : ℕ) : Bool :=
  decide (64 ≤ r.tn) && decide ((r.n : ℚ) * (6931472 / 10000000) ≤ rho ^ j * (1 - 1 / r.T) / (2 * U))
def Row.K (r : Row) : ℚ := r.T ^ 128 / 2 ^ r.n

def rowOK (N : ℕ) (V U P : ℚ) (L : List Row) (d : ℕ) : Bool :=
  let r := L.getD d default
  if r.tag = 0 then decide (0 < d) && decide (P ^ d * bnd N L 0 ≤ r.val N)
  else if r.tag = 1 then r.okE U (256 - d) && decide (r.K < 1) && decide (1 ≤ r.val N * (1 - r.K))
  else if r.tag = 2 then decide (0 < d) && decide ((q : ℚ) * bnd N L (d - 1) ≤ r.val N)
  else r.okE V d && decide (r.K < 1) &&
    decide ((q : ℚ) ^ d * Hybrids.Rg2C.piInv V ≤ r.val N * (1 - r.K))

def blockOK (N : ℕ) (V U P0 : ℚ) (L : List Row) : Bool :=
  decide (0 < V) && decide (10 ≤ U) && decide (0 ≤ P0) &&
    decide (2 * (3141593 / 1000000) * U ≤ P0 ^ 2) &&
    decide (70231389093889 ≤ U * (4 * (3141592 / 1000000) ^ 2 * V)) &&
    decide ((L.getD 0 default).tag = 1) &&
    (List.range 257).all (rowOK N V U (P0 * (1 + 1 / 1000000000)) L)

def term (k l N : ℕ) (L1 L2 : List Row) (d : ℕ) : ℚ :=
  (bnd N L2 d ^ k - 1) * (bnd N L1 d / (q : ℚ) ^ d) ^ l
def total (k l N : ℕ) (L1 L2 : List Row) : ℚ :=
  (bnd N L1 0 ^ l * bnd N L2 0 ^ k - 1) + ((List.range 257).map fun j =>
    ((Nat.descFactorial 256 j / j.factorial : ℕ) : ℚ) * term k l N L1 L2 (256 - j)).sum

theorem rho_pow : rho ^ 128 ≤ (q : ℚ) := by decide +kernel

theorem r2_ok (j : ℕ) : ((rho ^ j : ℚ) : ℝ) ^ 256 ≤ (q : ℝ) ^ (2 * j) := by
  have h : (rho ^ j) ^ 256 ≤ (q : ℚ) ^ (2 * j) := by
    have h0 : (0 : ℚ) ≤ rho := by unfold rho; norm_num
    calc (rho ^ j) ^ 256 = (rho ^ 128) ^ (2 * j) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (q : ℚ) ^ (2 * j) := pow_le_pow_left₀ (pow_nonneg h0 _) rho_pow _
  exact_mod_cast h

theorem rho_nonneg (j : ℕ) : (0 : ℝ) ≤ ((rho ^ j : ℚ) : ℝ) := by
  have : (0 : ℚ) ≤ rho ^ j := pow_nonneg (by unfold rho; norm_num) _
  exact_mod_cast this

theorem K_sound {r : Row} {U : ℚ} {j : ℕ} (h : r.okE U j = true) {u : ℝ} (hu : 0 < u) (huU : u ≤ U) :
    1 ≤ (r.T : ℝ) ∧ (r.T : ℝ) ^ 128 * exp (-(((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * u))) ≤ (r.K : ℝ) := by
  simp only [Row.okE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h64, hn⟩ := h
  have hT : (1 : ℚ) ≤ r.T := by unfold Row.T; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by linarith)
  have hT' : (1 : ℝ) ≤ r.T := by exact_mod_cast hT
  refine ⟨hT', ?_⟩
  have hU : (0 : ℝ) < U := hu.trans_le huU
  have hT0 : (0 : ℝ) < r.T := by linarith
  have hfac : (0 : ℝ) ≤ 1 - 1 / (r.T : ℝ) := by
    rw [sub_nonneg, div_le_one hT0]; exact hT'
  have hr := rho_nonneg j
  have hn' : (r.n : ℝ) * (6931472 / 10000000) ≤ ((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * U) := by
    have := (Rat.cast_le (K := ℝ)).2 hn; push_cast at this ⊢; exact this
  have hy : ((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * U) ≤
      ((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * u) :=
    div_le_div_of_nonneg_left (mul_nonneg hr hfac) (by linarith) (by linarith)
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hn2 : (r.n : ℝ) * Real.log 2 ≤ (r.n : ℝ) * (6931472 / 10000000) :=
    mul_le_mul_of_nonneg_left (by norm_num at hl ⊢; linarith) (Nat.cast_nonneg _)
  have he : exp (-(((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * u))) ≤ 1 / 2 ^ r.n := by
    calc exp (-(((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * u))) ≤ exp (-((r.n : ℝ) * Real.log 2)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 ^ r.n := by
          rw [Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast,
            one_div]
  calc (r.T : ℝ) ^ 128 * exp (-(((rho ^ j : ℚ) : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * u)))
      ≤ (r.T : ℝ) ^ 128 * (1 / 2 ^ r.n) := mul_le_mul_of_nonneg_left he (pow_nonneg hT0.le _)
    _ = (r.K : ℝ) := by unfold Row.K; push_cast; ring

end Rime.Lemmas.GaussianHints.Good
