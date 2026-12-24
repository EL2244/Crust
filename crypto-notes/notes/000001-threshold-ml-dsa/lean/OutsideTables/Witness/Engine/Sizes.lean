import OutsideTables.Statement.Engine.Translator
import MoulinTables.Witness.Engine.Sizes

/-! # Sizes of the join with the engine, and the rule on names -/
noncomputable section
namespace OutsideTables.Run.Sizes
open Common Finset Function Classical SeedEngine Wire Frame
open MoulinCores (bits)
open MoulinTables (Row prime floor)
open MoulinTables.Run.Sizes (b)
set_option exponentiation.threshold 1000

theorem far : bits Row.three.farBits = 1 / 2 ^ 160 := by simp only [Row.farBits]; exact b 160
/-- At the caps of `EngineNumbers`, with `2^128` calls of `H`, all terms outside the power are under `2^-93`, and the term for collisions in the end term is under `2^-228`. -/
theorem at_caps : let m₁ : ℕ := 2 ^ 120 + (4 * 2 ^ 19 + 1) * 2 ^ 100; let h₂ : ℕ := 2 ^ 128 + 34 * m₁; let m₂ : ℕ := 3 * m₁ + 2 ^ 19 * 2 ^ 100
    bits 122 + bits 125 + floor (2 ^ 65) h₂ m₂ ≤ bits 93 ∧ ((h₂ : ℝ) + 2 ^ 18 * (m₂ + 1)) ^ 2 * bits 512 ≤ bits 228 := by
  simp only [floor, Row.floor, far, b 217, b 299, b 333, b 490, b 93, b 122, b 125, b 512, b 228]
  constructor <;> norm_num
/-- With 25 helpers, at most 12 corrupt, batches of 128 and `2^128` for each count but the hand-offs and tests, the engine and the names add under `2^-121`, the layer with
the guesses of a coin under `2^-117`, and all terms outside the power stay under `2^-93`. -/
theorem all_128 (p : Profile) (F : Frame p) (hM : p.M = 25) (hh : p.h = 12) (hD : Fintype.card F.Dg = 2 ^ 512) (hA : Fintype.card F.Mac = 2 ^ 256)
    (hK : Fintype.card F.R.K = 2 ^ 256) (hL : residues F.words.check.Λ = 2 ^ 256) :
    let m₁ : ℕ := 2 ^ 128 + (4 * 128 + 1) * 2 ^ 128; let h₂ : ℕ := 2 ^ 128 + 34 * m₁; let m₂ : ℕ := 3 * m₁ + 128 * 2 ^ 100
    F.error (2 ^ 256) (2 ^ 128 + 2 ^ 128) (2 ^ 128) + ((2 ^ 128 + 2 ^ 128 : ℕ) : ℝ) ^ 2 / Fintype.card F.Dg ≤ bits 121 ∧
    layer p (2 ^ 65) (2 ^ 128) (2 ^ 100) (bits 256) (1 / prime ^ 4) + m₂ * bits 256 ≤ bits 117 ∧ bits 121 + bits 117 + floor (2 ^ 65) h₂ m₂ ≤ bits 93 := by
  have p0 : SeedEngine.parts 0 = 0 := by decide
  have q : (prime : ℝ) = 506115506930881 := by norm_num
  simp only [Frame.error, layer, hM, hh, hD, hA, hK, hL, p0, q, floor, Row.floor, far, b 217, b 299, b 333, b 490, b 93, b 121, b 117, b 511, b 256]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num
/-- The step to the published form of SelfTargetMSIS costs `(n + 2)²/2^384`, here at the coarse count `n = h₂ + 544 m₂ + 4` of the solver's calls. -/
def published (most m b : ℕ) : ℝ := let m₁ := m + (4 * most + 1) * b; let h₂ := 2 ^ 128 + 34 * m₁; let m₂ := 3 * m₁ + most * 2 ^ 100
  ((h₂ + 544 * m₂ + 4 + 2 : ℕ) : ℝ) ^ 2 / 2 ^ 384
/-- It is under `2^-119` at the caps of `EngineNumbers`. At `2^128` moves and reads it is over `2^-89` for batches of 128 and over `2^-65` for `2^19`, above the floor. -/
theorem published_step : published (2 ^ 19) (2 ^ 120) (2 ^ 100) ≤ 1 / 2 ^ 119 ∧ 1 / 2 ^ 89 ≤ published 128 (2 ^ 128) (2 ^ 128) ∧
    1 / 2 ^ 65 ≤ published (2 ^ 19) (2 ^ 128) (2 ^ 128) := by
  simp only [published]; refine ⟨?_, ?_, ?_⟩ <;> norm_num
variable {p : Profile} {F : Frame p}
/-- Two requests under one name clash exactly if their sets, sizes or salts of holders (also of those outside the set) differ, and requests under different names do not clash. -/
theorem clash_iff (rid rid' : F.Dg) (o o' : F.Order) : ((({} : F.Home).file rid o).file rid' o').clash ↔ rid = rid' ∧ o.toOrder ≠ o'.toOrder := by
  by_cases e : rid = rid'
  · subst e; simp [Home.file]
  · have : F.number rid' ≠ F.number rid := fun h => e ((Fintype.equivFin F.Dg).injective (Fin.ext h)).symm
    simp [Home.file, update_of_ne this, e]

end OutsideTables.Run.Sizes
