import Graupel.Adaptive.Keygen.Proof.Back.Rounds.Line
import Graupel.Proof.IdealKeygen.LowCore
open Common.Hop Common.Hop.Key Graupel.Rejection
/-! # The way back: a run that reads r through its verdicts alone -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Round
open Classical Function Common
open Graupel.Proof.Gamma (worth shows worth_ret worth_draw worth_skip worth_ask worth_le_one avg_scale Caller)
open Graupel.Proof.Sign (Engine)
open Graupel.IdealKeygen (Drift)
open Graupel.IdealKeygen.Gate (drifted tilt_le)
open scoped ENNReal
variable {α β : Type} {E : Engine} {N : ℕ}

theorem mean_ask {c n} (h : n < N ∧ GoodChallenge c) (k) (μ : PMF α) (φ : α → Fin 128 → ℝ) (w : α → ℝ≥0∞) :
    avg μ (fun x => w x * worth E N (.ask c k) (φ x) n) =
      avg E.P0 fun l => ∑' b, avg μ fun x => w x * shows E c l b (φ x) * worth E N (k (some (l, b))) (φ x) (n + 1) := by
  simp only [worth_ask h, ← avg_scale]
  rw [avg_comm]
  refine congrArg _ (funext fun l => ?_)
  simp only [avg, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
/-- An order on weights that each verdict keeps holds for each run. -/
theorem adapt (μ : PMF α) (ν : PMF β) (φ : α → Fin 128 → ℝ) (ψ : β → Fin 128 → ℝ) (F : ℝ≥0∞)
    (Good : ℕ → (α → ℝ≥0∞) → (β → ℝ≥0∞) → Prop) (last : ∀ n w w', n ≤ N → Good n w w' → avg μ w ≤ F * avg ν w')
    (step : ∀ n w w' c l b, GoodChallenge c → Good n w w' →
      Good (n + 1) (fun x => w x * shows E c l b (φ x)) fun y => w' y * shows E c l b (ψ y)) (P : Caller) :
    ∀ n w w', n ≤ N → Good n w w' →
      avg μ (fun x => w x * worth E N P (φ x) n) ≤ F * avg ν fun y => w' y * worth E N P (ψ y) n := by
  induction P with
  | ret b =>
    intro n w w' hn hw
    cases b
    · simp only [worth_ret, indB, Bool.false_eq_true, if_false, mul_zero, Key.avg_const, le_refl]
    · simpa only [worth_ret, indB, if_true, mul_one] using last n w w' hn hw
  | draw q k ih =>
    intro n w w' hn hw
    have e {γ : Type} (μ : PMF γ) (φ : γ → Fin 128 → ℝ) (w : γ → ℝ≥0∞) : avg μ (fun x => w x * worth E N (.draw q k) (φ x) n) =
        avg q fun b => avg μ fun x => w x * worth E N (k b) (φ x) n := by
      simp only [worth_draw, ← avg_scale]; exact avg_comm ..
    rw [e, e, ← avg_scale]
    exact avg_mono _ fun b => ih b n w w' hn hw
  | ask c k ih =>
    intro n w w' hn hw
    by_cases h : n < N ∧ GoodChallenge c
    · rw [mean_ask h, mean_ask h, ← avg_scale]
      refine avg_mono _ fun l => ?_
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun b => ih _ _ _ _ h.1 (step n w w' c l b h.2 hw)
    · simp only [worth_skip h]; exact ih _ n w w' hn hw
/-- **Lemma 7 for one run.** -/
theorem back {bits : ℕ} (hN : N ≤ 2 ^ 60) (hb : 40 ≤ bits) (hg : ∀ l, 0 < E.g l ∧ E.g l ≤ 0.5675) (d : Drift) (a : Fin 128 → ℝ) (P) :
    avg (gridGaussian bits) (fun r => worth E N P (drifted d r) 0) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (each 128 fun k => gauss 2 (a k)) (fun γ => if ∀ k, |γ k - a k| ≤ 52 then worth E N P (drifted d fun k => γ k - a k) 0 else 0) +
        .ofReal (2 ^ (-158 : ℝ)) := by
  have := adapt (E := E) (N := N) (gridGaussian bits) (each 128 fun k => gauss 2 (a k)) (drifted d) (fun γ => drifted d fun k => γ k - a k)
    (.ofReal (2 ^ (0.0001 : ℝ)))
    (fun n w w' => ∃ v, Curved (n * (3.11 * (12 * Rejection.slope) ^ 2)) (n * (4e-7 * (12 * Rejection.slope) ^ 2)) v ∧
      w = (fun y => if ∀ k, |y k| ≤ 31 then v y else 0) ∧ w' = fun γ => if ∀ k, |γ k - a k| ≤ 52 then v fun k => γ k - a k else 0)
    (fun n w w' hn ⟨v, ⟨f, hf⟩, e, e'⟩ => by
      rw [e, e']
      refine ratio ⟨f, fun y hy => ⟨(hf y hy).1, fun k => ((hf y hy).2 k).mono ?_ ?_⟩⟩ hb a
      all_goals
        have : (n : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hn.trans hN
        exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num [Rejection.slope]))
    (fun n w w' c l b hc ⟨v, hv, e, e'⟩ => by
      have := hv.step
        (E := { E with g := fun l => E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * (d.1.1 k + d.2.1 k : ℝ)) })
        (fun l => (mul_le_mul (hg l).2 (tilt_le hc d) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)) hc l b
      refine ⟨fun r => v r * shows E c l b (drifted d r), ?_, ?_, ?_⟩
      · simp only [Nat.cast_succ, add_mul, one_mul]
        convert this using 3 with r
        simp only [shows, drifted, mul_add (autocorrelation c _ : ℝ) (r _), Finset.sum_add_distrib, mul_add (-Rejection.slope),
          Real.exp_add]
        congr 2; ring
      · simp only [e, ite_mul, zero_mul]
      · simp only [e', ite_mul, zero_mul]) P 0 _ _
    (Nat.zero_le _) ⟨fun _ => 1, ⟨fun _ => 1, fun _ _ => ⟨ENNReal.ofReal_one.symm, fun _ => by
      simpa using between_up (A := 1) (b := 0) zero_le_one⟩⟩, rfl, rfl⟩
  simp only [ite_mul, one_mul, zero_mul] at this
  refine le_trans (avg_mono _ fun r => ?_) ((Proof.Hops.Core.avg_add ..).trans_le (add_le_add this tail))
  split_ifs
  exacts [le_self_add, (worth_le_one ..).trans le_add_self]
end Graupel.Adaptive.Keygen.Back.Round
