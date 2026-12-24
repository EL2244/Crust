import Rime.Model.Functions
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Sampler.Accept
open Common
noncomputable section
namespace Rime.Constants
open Finset Real
variable {α : Type}

def mean64 (f : ℕ → ℝ) : ℝ := (∑ k ∈ range (2 ^ 64), f k) / 2 ^ 64

theorem mark_sum_le (n : ℕ) (f : ℕ → ℝ) : ∑ x : B n, f (le x) = ∑ k ∈ range (256 ^ n), f k := by
  rw [← Fin.sum_univ_eq_sum_range f, ← (finFunctionFinEquiv (m := 256) (n := n)).sum_comp]
  simp only [finFunctionFinEquiv_apply]; rfl

theorem mark_bind_le (q : ℕ → PMF α) (v : α) :
    ((unif (B 8)).bind (fun U => q (le U)) v).toReal = mean64 fun k => (q k v).toReal := by
  have hc : Fintype.card (B 8) = 2 ^ 64 := by simp [B]
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun U _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, hc, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← mul_sum, mean64, mark_sum_le 8 fun k => (q k v).toReal, show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num, div_eq_inv_mul,
    Nat.cast_pow, Nat.cast_ofNat]

theorem mean64_ite (m : ℕ) (a b : ℝ) :
    mean64 (fun k => if k < m then a else b) = (min m (2 ^ 64) : ℕ) / 2 ^ 64 * a + (1 - (min m (2 ^ 64) : ℕ) / 2 ^ 64) * b := by
  have h1 : (range (2 ^ 64)).filter (· < m) = range (min m (2 ^ 64)) := by ext k; simp only [mem_filter, mem_range]; omega
  have h2 : #((range (2 ^ 64)).filter fun k => ¬ k < m) = 2 ^ 64 - min m (2 ^ 64) := by
    have := card_filter_add_card_filter_not (s := range (2 ^ 64)) (· < m)
    rw [h1, card_range, card_range] at this; omega
  rw [mean64, sum_ite, sum_const, sum_const, h1, h2, card_range, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (min_le_right _ _), Nat.cast_pow, Nat.cast_ofNat]
  field_simp

def passes (N W : ℤ) : ℝ := (min (W / N).toNat (2 ^ 64) : ℕ) / 2 ^ 64

theorem test_law (N W : ℤ) (hN : 0 < N) (x y v : α) [DecidableEq α] :
    ((unif (B 8)).bind (fun R => (pure (if N * ((le R : ℕ) + 1) ≤ W then x else y) : PMF α)) v).toReal =
      passes N W * (if v = x then 1 else 0) + (1 - passes N W) * if v = y then 1 else 0 := by
  rw [mark_bind_le (fun k => (pure (if N * ((k : ℕ) + 1) ≤ W then x else y) : PMF α)), passes, ← mean64_ite]
  congr 1; funext k
  have : N * ((k : ℤ) + 1) ≤ W ↔ k < (W / N).toNat := by
    rw [Int.lt_toNat, mul_comm, ← Int.le_ediv_iff_mul_le hN]; omega
  change ((PMF.pure _ : PMF α) v).toReal = _
  by_cases h : k < (W / N).toNat
  · rw [if_pos (this.2 h), if_pos h, PMF.pure_apply]; split_ifs <;> simp
  · rw [if_neg (mt this.1 h), if_neg h, PMF.pure_apply]; split_ifs <;> simp

theorem mark_weigh (N a : ℤ) (hN : 0 < N) (ha : 0 ≤ a) :
    N / 2 ^ 64 * passes N (2 ^ 32 * a) ≤ min ((N : ℝ) / 2 ^ 64) ((a : ℝ) / 2 ^ 96) ∧
      min ((N : ℝ) / 2 ^ 64) ((a : ℝ) / 2 ^ 96) - N / 2 ^ 64 / 2 ^ 64 ≤ N / 2 ^ 64 * passes N (2 ^ 32 * a) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨lo, hi⟩ := Lemmas.Sampler.Rime.fdiv_bounds (2 ^ 32 * a) hN
  rw [Int.fdiv_eq_ediv_of_nonneg _ hN.le] at lo hi
  have h0 : 0 ≤ 2 ^ 32 * a / N := Int.ediv_nonneg (by positivity) hN.le
  have hc : (((2 ^ 32 * a / N).toNat : ℕ) : ℝ) = ((2 ^ 32 * a / N : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  unfold passes
  rw [Nat.cast_min, hc]
  set d : ℝ := ((2 ^ 32 * a / N : ℤ) : ℝ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at lo hi
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have e : (N : ℝ) / 2 ^ 64 * (2 ^ 32 * a / N / 2 ^ 64) = a / 2 ^ 96 := by field_simp
  have k : 0 ≤ (N : ℝ) / 2 ^ 64 := by positivity
  have u1 : (N : ℝ) / 2 ^ 64 * (d / 2 ^ 64) ≤ a / 2 ^ 96 := by
    rw [← e]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (by positivity)) k
  have u2 : (a : ℝ) / 2 ^ 96 - N / 2 ^ 64 / 2 ^ 64 ≤ N / 2 ^ 64 * (d / 2 ^ 64) := by
    have : (N : ℝ) / 2 ^ 64 * ((2 ^ 32 * a / N - 1) / 2 ^ 64) ≤ N / 2 ^ 64 * (d / 2 ^ 64) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lo.le (by positivity)) k
    rw [← e]; linarith [show (N : ℝ) / 2 ^ 64 * ((2 ^ 32 * a / N - 1) / 2 ^ 64) =
      N / 2 ^ 64 * (2 ^ 32 * a / N / 2 ^ 64) - N / 2 ^ 64 / 2 ^ 64 by ring]
  have k' : 0 ≤ (N : ℝ) / 2 ^ 64 / 2 ^ 64 := by positivity
  rcases le_total d (2 ^ 64) with h | h
  · rw [min_eq_left h]
    refine ⟨le_min ?_ u1, (sub_le_sub_right (min_le_right _ _) _).trans u2⟩
    exact mul_le_of_le_one_right k (by rw [div_le_one (by positivity)]; linarith)
  · rw [min_eq_right h, div_self (by positivity : (2 : ℝ) ^ 64 ≠ 0), mul_one]
    refine ⟨le_min le_rfl ?_, by linarith [min_le_left ((N : ℝ) / 2 ^ 64) ((a : ℝ) / 2 ^ 96)]⟩
    refine le_trans ?_ u1
    exact le_mul_of_one_le_right k (by rw [one_le_div (by positivity)]; linarith)

theorem verdict_law (Φ : ℕ) (h0 : 0 < Φ) (h1 : Φ < 2 ^ 64) (a g : ℤ) :
    let law : PMF Verdict := (unif (B 8)).bind fun U => (unif (B 8)).bind fun R => pure
      (if le U < Φ then (if (Φ * ((le R : ℕ) + 1) : ℤ) ≤ 2 ^ 32 * a then .accept else .mark)
      else if (2 ^ 64 - Φ) * ((le R : ℕ) + 1 : ℤ) ≤ 2 ^ 32 * g then .accept else .excuse)
    (law .accept).toReal = (Φ : ℤ) / 2 ^ 64 * passes Φ (2 ^ 32 * a) +
        ((2 ^ 64 - Φ : ℤ) : ℝ) / 2 ^ 64 * passes (2 ^ 64 - Φ) (2 ^ 32 * g) ∧
      (law .mark).toReal = (Φ : ℝ) / 2 ^ 64 - (Φ : ℤ) / 2 ^ 64 * passes Φ (2 ^ 32 * a) := by
  intro law
  have key (v : Verdict) : (law v).toReal = (Φ : ℝ) / 2 ^ 64 *
      (passes Φ (2 ^ 32 * a) * (if v = .accept then 1 else 0) + (1 - passes Φ (2 ^ 32 * a)) * if v = .mark then 1 else 0) +
      (1 - (Φ : ℝ) / 2 ^ 64) * (passes (2 ^ 64 - Φ) (2 ^ 32 * g) * (if v = .accept then 1 else 0) +
        (1 - passes (2 ^ 64 - Φ) (2 ^ 32 * g)) * if v = .excuse then 1 else 0) := by
    have := mark_bind_le (fun k => (unif (B 8)).bind fun R => (pure
      (if k < Φ then (if (Φ * ((le R : ℕ) + 1) : ℤ) ≤ 2 ^ 32 * a then .accept else .mark)
      else if (2 ^ 64 - Φ) * ((le R : ℕ) + 1 : ℤ) ≤ 2 ^ 32 * g then .accept else .excuse) : PMF Verdict)) v
    rw [show law v = _ from rfl, this, ← test_law _ _ (by exact_mod_cast h0), ← test_law _ _ (by omega)]
    have hm := mean64_ite Φ
    rw [min_eq_left h1.le] at hm
    rw [← hm]
    congr 1; funext k
    split_ifs <;> rfl
  rw [key, key]
  push_cast
  simp only [if_true]
  constructor <;> ring
end Rime.Constants
