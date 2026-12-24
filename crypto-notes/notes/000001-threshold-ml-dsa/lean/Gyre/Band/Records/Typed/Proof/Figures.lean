import Gyre.Band.Records.Typed.Statement
/-! # Wide masks on the party with typed inputs and resharing: the sizes of the terms -/
namespace Gyre.Band.Records.Typed
open Common Gyre.Records Gyre.Records.Typed
open Gyre.Engine (Setup)
open Gyre.Reshare (luck)
set_option exponentiation.threshold 1200

theorem choose_128 : Nat.choose 128 64 = 23951146041928082866135587776380551750 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem choose_256 : Nat.choose 256 128 = 5768658823449206338089748357862286887740211701975162032608436567264518750790 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem luck_nonneg (p : Setup) : 0 ≤ luck p := by unfold luck; positivity
theorem clash_nonneg (π : Primitives) : 0 ≤ π.clash := ENNReal.toReal_nonneg
theorem guesses_nonneg (p : Setup) (π : Primitives) (Q a : ℕ) : 0 ≤ guesses p π Q a := by
  have := clash_nonneg π; unfold guesses; positivity
/-- The term of soundness alone is a lower bound. -/
theorem le_oracle (p : Setup) (π : Primitives) (Q a : ℕ) {c r : ℕ} (hc : p.T.choose (min (p.f + 2) (p.T / 2)) = c) (hr : r ≤ p.rows) :
    (p.T + 1) * Q * (c * r / (q : ℝ) ^ 16) ≤ oracle p π Q a := by
  have h₁ : c * r / (q : ℝ) ^ 16 ≤ luck p := by
    rw [luck, hc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 hr) (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)
  have h₂ : (0 : ℝ) ≤ clashes p Q := by unfold clashes; positivity
  have h₃ := guesses_nonneg p π.bare ((p.T + 1) * (Q + 3 * a)) (p.N + 5 * a)
  have h₄ : ((p.T : ℝ) + 1) * Q ≤ ((p.T + 1) * (Q + 3 * a) : ℕ) + (p.N + p.T) * (p.N + 5 * a : ℕ) := by
    have : (0 : ℝ) ≤ (p.T + 1) * (3 * a) + (p.N + p.T) * (p.N + 5 * a) := by positivity
    push_cast; linarith
  have := mul_le_mul h₄ h₁ (by positivity) (by positivity)
  dsimp only [oracle]; linarith
theorem figures : Figures := by
  refine ⟨fun p π Q a hT hN hr hs hc hQ ha => ?_, fun p π a hT hf hr => ?_, fun p π a hT hf hr => ?_, fun p π a hT hN hs => ?_, fun NG N => ?_⟩
  · have hl : luck p ≤ (23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16 := by
      have : p.T.choose (min (p.f + 2) (p.T / 2)) ≤ 23951146041928082866135587776380551750 :=
        (Nat.choose_le_choose _ hT).trans ((Nat.choose_le_middle _ 128).trans_eq choose_128)
      unfold luck; gcongr <;> exact_mod_cast ‹_›
    have := luck_nonneg p; have := clash_nonneg π
    have hT : (p.T : ℝ) ≤ 128 := by exact_mod_cast hT
    have hN : (p.N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
    have hs : (π.slots : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hs
    have hQ : (Q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
    have ha : (a : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ha
    simp only [oracle, guesses, clashes, show π.bare.slots = π.slots from rfl, show π.bare.clash = π.clash from rfl]
    push_cast
    calc _ ≤ ((128 + 1) * (2 ^ 128 + 3 * 2 ^ 64) + (2 ^ 20 + 128) * (2 ^ 20 + 5 * 2 ^ 64)) *
          ((23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16) +
        ((4 * ((128 + 1) * (2 ^ 128 + 3 * 2 ^ 64)) + 2 * 2 ^ 20 * (2 ^ 20 + 5 * 2 ^ 64) + 2 * (2 ^ 40) ^ 2) / 2 ^ 256 +
          8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((128 + 1) * (2 ^ 128 + 3 * 2 ^ 64) + (2 ^ 20 + 5 * 2 ^ 64) + 1) ^ 2 / 2 ^ 512 +
          (2 ^ 40) ^ 2 * (1 / 2 ^ 250)) + (128 + 4) ^ 4 * (2 ^ 128 + 1) ^ 2 / 2 ^ 512 := by gcongr
      _ ≤ _ := by norm_num [q]
  · refine le_trans ?_ (le_oracle p π _ a (c := 23951146041928082866135587776380551750)
      (by rw [hT, min_eq_right (by omega)]; exact choose_128) hr)
    rw [hT]; norm_num [q]
  · refine le_trans ?_ (le_oracle p π _ a (c := 5768658823449206338089748357862286887740211701975162032608436567264518750790)
      (by rw [hT, min_eq_right (by omega)]; exact choose_256) hr)
    rw [hT]; norm_num [q]
  · have := luck_nonneg p; have := clash_nonneg π
    have h : (1 : ℝ) ≤ 8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((128 + 1) * (2 ^ 208 + 3 * a) + (2 ^ 20 + 5 * a) + 1) ^ 2 / 2 ^ 512 := by
      refine le_trans (b := 8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((128 + 1) * (2 ^ 208 + 3 * 0) + (2 ^ 20 + 5 * 0) + 1) ^ 2 / 2 ^ 512) (by norm_num) ?_
      gcongr <;> positivity
    simp only [oracle, guesses, clashes, show π.bare.slots = π.slots from rfl, show π.bare.clash = π.clash from rfl, hT, hN, hs]
    push_cast
    refine h.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_)
      (by positivity))) (by positivity))
    norm_num
  · rw [show (NG : ℝ) * (N / 2 ^ 199 + N / 2 ^ 299) = (NG * N : ℕ) * (1 / 2 ^ 199 + 1 / 2 ^ 299) by push_cast; ring]
    generalize NG * N = x
    refine ⟨fun h => by_contra fun n => ?_, fun h => ?_⟩
    · have : (2 : ℝ) ^ 71 ≤ x := by exact_mod_cast not_lt.1 n
      linarith
    · have : (x : ℝ) ≤ 2 ^ 71 - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast h
      linarith
end Gyre.Band.Records.Typed
