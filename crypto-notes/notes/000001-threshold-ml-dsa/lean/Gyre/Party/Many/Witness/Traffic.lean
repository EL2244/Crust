import Gyre.Party.Many.Proof.More
import Gyre.Party.Many.Proof.Figures
/-! # The numbers at the traffic that the moves can carry

`Small` and `Figures` cap the bytes of all deliveries at `2 ^ 64` units of nine bytes. At 17 of 25 a signature delivers about `2 ^ 23.6` such units to its members, so that
cap is reached at about `2 ^ 40` signatures. The same numbers hold at `2 ^ 90` units and `2 ^ 72` frames, which is more than `2 ^ 64` signatures deliver. -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open Gyre.Engine (Setup)
open Gyre.Reshare (luck)
open Gyre.Party.Bridge (twins)

/-- At `2 ^ 128` calls of the hash, `2 ^ 64` other moves, `2 ^ 90` units of nine bytes and `2 ^ 72` frames, the term for luck is at most `2 ^ -84` up to 128 members
and `2 ^ -188` up to 25, where all terms for the oracle are at most `2 ^ -120` together, beside the chance of two equal link keys. -/
def Traffic : Prop := ∀ (p : Setup) κ (K Q a F G : ℕ), p.N ≤ 2 ^ 20 → p.rows ≤ 2 ^ 24 → K ≤ 2 ^ 40 → Q ≤ 2 ^ 128 → a ≤ 2 ^ 64 → F ≤ 2 ^ 90 → G ≤ 2 ^ 72 →
  let Q₀ := callsOf p Q a F; let a₀ := movesOf a G; let π := primitives p κ K
  let z := ((p.T + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p
  (p.T ≤ 128 → z ≤ 1 / 2 ^ 84) ∧ (p.T ≤ 25 → z ≤ 1 / 2 ^ 188 ∧
    Band.Records.Typed.oracle p π Q₀ a₀ + twins Q₀ + Drawn.guessed p K Q a ≤ 1 / 2 ^ 120 + K ^ 2 * π.clash)

set_option exponentiation.threshold 600 in
theorem traffic : Traffic := by
  intro p κ K Q a F G hN hr hK hQ ha hF hG Q₀ a₀ π z
  have c₁ : Q₀ ≤ 2 ^ 128 + 2 ^ 117 := by
    have : (2 ^ 23 + 32 * p.N) * (F + a) ≤ (2 ^ 23 + 32 * 2 ^ 20) * (2 ^ 90 + 2 ^ 64) := by gcongr
    simp only [Q₀, callsOf]; omega
  have c₂ : a₀ ≤ 2 ^ 81 := by simp only [a₀, movesOf]; omega
  have N : (p.N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have k : (K : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hK
  have q₁ : (Q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
  have a₁ : (a : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ha
  have d₁ : (Q₀ : ℝ) ≤ 2 ^ 128 + 2 ^ 117 := by exact_mod_cast c₁
  have d₂ : (a₀ : ℝ) ≤ 2 ^ 81 := by exact_mod_cast c₂
  have l₀ : 0 ≤ luck p := by unfold luck; positivity
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · have l : luck p ≤ (23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16 := by
      have : p.T.choose (min (p.f + 2) (p.T / 2)) ≤ 23951146041928082866135587776380551750 :=
        (Nat.choose_le_choose _ hT).trans ((Nat.choose_le_middle _ 128).trans_eq Band.Records.Typed.choose_128)
      unfold luck; gcongr <;> exact_mod_cast ‹_›
    have T : (p.T : ℝ) ≤ 128 := by exact_mod_cast hT
    exact le_trans (b := ((128 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 81) + (2 ^ 20 + 128) * (2 ^ 20 + 5 * 2 ^ 81)) *
      ((23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16)) (by unfold z; gcongr) (by norm_num [q])
  have T : (p.T : ℝ) ≤ 25 := by exact_mod_cast hT
  have l := luck_le hT hr
  have one : (((p.T : ℝ) + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p ≤ 1 / 2 ^ 188 :=
    le_trans (b := ((25 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 81) + (2 ^ 20 + 25) * (2 ^ 20 + 5 * 2 ^ 81)) * (5200301 * 2 ^ 24 / (q : ℝ) ^ 16))
      (by gcongr) (by norm_num [q])
  refine ⟨one, ?_⟩
  have e : π.bare.clash = π.clash := rfl
  have s : π.bare.slots = K := rfl
  simp only [Band.Records.Typed.oracle, Records.guesses, Records.Typed.clashes, Bridge.twins, Drawn.guessed, e, s]
  push_cast
  generalize (K : ℝ) ^ 2 * π.clash = w
  refine le_trans (b := 1 / 2 ^ 188 + ((4 * ((25 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 81)) + 2 * 2 ^ 20 * (2 ^ 20 + 5 * 2 ^ 81) + 2 * (2 ^ 40) ^ 2) / 2 ^ 256 +
    8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((25 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 81) + (2 ^ 20 + 5 * 2 ^ 81) + 1) ^ 2 / 2 ^ 512 + w) +
    (25 + 4) ^ 4 * (2 ^ 128 + 2 ^ 117 + 1) ^ 2 / 2 ^ 512 + (2 * (2 ^ 128 + 2 ^ 117)) ^ 2 / 2 ^ 512 +
    ((128 * 2 ^ 128 + (2 ^ 20) ^ 2) / 2 ^ 256 + ((2 ^ 20 + 2 ^ 40 + 4 * 2 ^ 64) * 2 ^ 128 + (2 ^ 20 + 2 ^ 40) ^ 2 + 5 * (2 ^ 64) ^ 2) / 2 ^ 512))
    (by gcongr) ?_
  have key {x₁ x₂ x₃ x₄ x₅ x₆ y : ℝ} (h : x₁ + x₂ + x₃ + x₄ + x₅ + x₆ ≤ y) : x₁ + (x₂ + x₃ + w) + x₄ + x₅ + x₆ ≤ y + w := by linarith
  exact key (by norm_num)
end Gyre.Party.Many
