import Nunatak.Band.Proof.Mean.Shapes
/-! # The bounds on a signer's view whose means over the matrix are taken

The distance of a signer's views is at most `etaOpen A + 2 etaStop A + 2 tailS tailLa`. Each of `etaOpen` and `etaStop` sums
moduli over the frequencies that live in few slots and, for each range of larger slot counts, the root of a constant times a
sum of squares, with weights on types chosen for that range. The weights have short binary expansions. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

/-! ## Opened views -/

/-- The ranges of slot counts that take sums of squares in the opened views; slot counts 1 to 68 take moduli. -/
def openLo : Fin 7 → ℕ := ![69, 81, 97, 129, 161, 193, 225]
def openHi : Fin 7 → ℕ := ![80, 96, 128, 160, 192, 224, 256]
/-- The weights on types for each range, the same on the nonce and the commitment. -/
def openW : Fin 7 → Env.Weights := ![⟨5 / 128, 1 / 128, 5 / 128, 1 / 128, 11 / 256⟩,
  ⟨13 / 512, 1 / 128, 13 / 512, 1 / 128, 7 / 256⟩, ⟨9 / 1024, 1 / 128, 9 / 1024, 1 / 128, 19 / 2048⟩,
  ⟨1 / 512, 1 / 256, 1 / 512, 1 / 256, 17 / 8192⟩, ⟨3 / 8192, 1 / 256, 3 / 8192, 1 / 256, 25 / 65536⟩,
  ⟨5 / 65536, 1 / 256, 5 / 65536, 1 / 256, 21 / 262144⟩, ⟨13 / 262144, 1 / 256, 13 / 262144, 1 / 256, 27 / 524288⟩]
/-- The bound on the distance of the opened views for the matrix `A`. -/
def etaOpen (A : Mat) : ℝ := part 1 68 Env.modZ Env.modR A +
  ∑ j, √(Env.capC (openW j) * part (openLo j) (openHi j) (Env.sqZ (openW j)) (Env.sqR (openW j)) A)

theorem openW_ok (j : Fin 7) : (openW j).Ok := by
  fin_cases j <;> norm_num [openW, Env.Weights.Ok]

/-- Each slot count from 1 to 256 lies in the range of moduli or in exactly one range of squares. -/
theorem open_cover : ∀ s ∈ Icc 1 256, (s ≤ 68 ∧ ∀ j, ¬(openLo j ≤ s ∧ s ≤ openHi j)) ∨
    (68 < s ∧ (∃ j, openLo j ≤ s ∧ s ≤ openHi j) ∧
      ∀ j k, openLo j ≤ s ∧ s ≤ openHi j → openLo k ≤ s ∧ s ≤ openHi k → j = k) := by
  decide +kernel

/-! ## Stopped views -/

/-- Slot counts 1 to `stopFew` take moduli in the stopped views. -/
def stopFew : ℕ := 48
def stopLo : Fin 5 → ℕ := ![49, 65, 86, 129, 193]
def stopHi : Fin 5 → ℕ := ![64, 85, 128, 192, 256]
/-- The weight of a coefficient of the commitment opened whole, and the tilt, for each range. -/
def stopTh : Fin 5 → ℝ := ![5 / 64, 1 / 32, 1 / 128, 1 / 4096, 1 / 32768]
def stopTau : Fin 5 → ℝ := ![5 / 8, 15 / 64, 29 / 512, 29 / 16384, 29 / 131072]
/-- The bound on the distance of the stopped views for the matrix `A`. -/
def etaStop (A : Mat) : ℝ := part 1 stopFew Env.modZs Env.modRs A +
  ∑ j, √(Env.capS (stopTh j) (stopTau j) * part (stopLo j) (stopHi j) Env.sqZs (Env.sqRs (stopTh j)) A)
/-- The parameter of the bound of Chernoff on the number of coefficients opened whole. -/
def tailLa : ℝ := 15 / 2

theorem stopW_ok (j : Fin 5) : 0 < stopTh j ∧ stopTh j < 1 ∧ 0 < stopTau j ∧ stopTau j ≤ 1 ∧
    stopTh j ≤ stopTau j * (1 - stopTh j) := by
  fin_cases j <;> norm_num [stopTh, stopTau]

/-- Each slot count from 1 to 256 lies in the range of moduli or in exactly one range of squares. -/
theorem stop_cover : ∀ s ∈ Icc 1 256, (s ≤ stopFew ∧ ∀ j, ¬(stopLo j ≤ s ∧ s ≤ stopHi j)) ∨
    (stopFew < s ∧ (∃ j, stopLo j ≤ s ∧ s ≤ stopHi j) ∧
      ∀ j k, stopLo j ≤ s ∧ s ≤ stopHi j → stopLo k ≤ s ∧ s ≤ stopHi k → j = k) := by
  decide +kernel

end Nunatak.Band.Mean
