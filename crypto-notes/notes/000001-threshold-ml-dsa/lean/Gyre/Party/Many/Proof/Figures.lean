import Gyre.Party.Many.Statement.More
import Gyre.Band.Records.Typed.Proof.Figures
/-! # The range of the numbers -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Reshare (luck)

set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  intro p κ K Q a F G Q₀ a₀ z
  have l₀ := Band.Records.Typed.luck_nonneg p
  have up : (Q : ℝ) ≤ Q₀ := by exact_mod_cast Nat.le_add_right _ _
  have low {c : ℕ} (hQ : 2 ^ 128 ≤ Q) (hr : p.rows = 2 ^ 24) (hc : p.T.choose (min (p.f + 2) (p.T / 2)) = c) :
      ((p.T : ℝ) + 1) * 2 ^ 128 * (c * 2 ^ 24 / (q : ℝ) ^ 16) ≤ z := by
    have h₁ : (c : ℝ) * 2 ^ 24 / (q : ℝ) ^ 16 ≤ luck p := by
      rw [luck, hc, hr]; push_cast
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h₂ : (2 : ℝ) ^ 128 ≤ Q₀ + 3 * a₀ := le_add_of_le_of_nonneg (le_trans (by exact_mod_cast hQ) up) (by positivity)
    exact mul_le_mul (le_add_of_le_of_nonneg (by gcongr) (by positivity)) h₁ (by positivity) (by positivity)
  refine ⟨?_, fun hQ hr => ⟨fun hT hf => ?_, fun hT hf => ?_⟩, fun hT hN hr hQ ha hF hG => ?_, fun hT hN hK hQ => ?_, fun hT hK ha h => ?_⟩
  · refine le_add_of_le_of_nonneg (le_trans (b := (128 * (Q : ℝ) + 0) / 2 ^ 256) (le_of_eq (by ring)) ?_) (by positivity)
    gcongr; positivity
  · refine le_trans ?_ (low (c := 23951146041928082866135587776380551750) hQ hr
      (by rw [hT, min_eq_right (by omega)]; exact Band.Records.Typed.choose_128))
    rw [hT]; norm_num [q]
  · refine le_trans ?_ (low (c := 6107086800) hQ hr (by rw [hT, hf]; decide +kernel))
    rw [hT]; norm_num [q]
  · have c₁ : Q₀ ≤ 2 ^ 128 + 2 ^ 100 := by
      have : (2 ^ 23 + 32 * p.N) * (F + a) ≤ (2 ^ 23 + 32 * 2 ^ 20) * (2 ^ 64 + 2 ^ 64) := by gcongr
      simp only [Q₀, callsOf]; omega
    have c₂ : a₀ ≤ 2 ^ 80 := by simp only [a₀, movesOf]; omega
    have l : luck p ≤ (23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16 := by
      have : p.T.choose (min (p.f + 2) (p.T / 2)) ≤ 23951146041928082866135587776380551750 :=
        (Nat.choose_le_choose _ hT).trans ((Nat.choose_le_middle _ 128).trans_eq Band.Records.Typed.choose_128)
      unfold luck; gcongr <;> exact_mod_cast ‹_›
    have T : (p.T : ℝ) ≤ 128 := by exact_mod_cast hT
    have N : (p.N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
    have d₁ : (Q₀ : ℝ) ≤ 2 ^ 128 + 2 ^ 100 := by exact_mod_cast c₁
    have d₂ : (a₀ : ℝ) ≤ 2 ^ 80 := by exact_mod_cast c₂
    exact le_trans (b := ((128 + 1) * (2 ^ 128 + 2 ^ 100 + 3 * 2 ^ 80) + (2 ^ 20 + 128) * (2 ^ 20 + 5 * 2 ^ 80)) *
      ((23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16)) (by unfold z; gcongr) (by norm_num [q])
  · have c := Band.Records.Typed.clash_nonneg (primitives p κ K).bare
    have u : (2 : ℝ) ^ 208 ≤ Q₀ := le_trans (by exact_mod_cast hQ) up
    have h : (1 : ℝ) ≤ 8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((128 + 1) * (Q₀ + 3 * a₀) + (2 ^ 20 + 5 * a₀) + 1) ^ 2 / 2 ^ 512 := by
      refine le_trans (b := 8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((128 + 1) * (2 ^ 208 + 3 * 0) + (2 ^ 20 + 5 * 0) + 1) ^ 2 / 2 ^ 512) (by norm_num) ?_
      gcongr <;> positivity
    have s : (primitives p κ K).bare.slots = 2 ^ 40 := hK
    simp only [Band.Records.Typed.oracle, Records.guesses, Records.Typed.clashes, s, hT, hN]
    push_cast
    refine h.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_)
      (by positivity))) (by positivity))
    norm_num
  · have T : (p.T : ℝ) ≤ 128 := by exact_mod_cast hT
    have k : (K : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hK
    have a₁ : (a : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ha
    have s : 0 ≤ kemSpread κ := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
    exact le_trans (b := 2 * 128 * 2 ^ 64 * 2 ^ 40 * (1 / 2 ^ 250)) (by unfold ahead; gcongr) (by norm_num)
end Gyre.Party.Many
