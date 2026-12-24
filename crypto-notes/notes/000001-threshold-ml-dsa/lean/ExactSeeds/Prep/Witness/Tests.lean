import ExactSeeds.Prep.Witness.FullMet
import ExactSeeds.Prep.Proof.Tests
/-! # Witness: the calls of a batch of 32 attempts among nine holders, by kind -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Full
open Design
open Common (q)
open SeedEngine.Setting (bound)

/-- **An honest batch makes 18 tests at most.** The honest environment for 32 attempts on new parts makes at most 5,557,121 calls of the
hash, 1,377 steps, 9 salts and 18 tests, on one name. These counts times the number of batches for `2⁶⁴` signatures lie within the caps,
and the bound of the engine at them is below `2⁻¹²⁰`. One batch is played. The counts by one number for all kinds put tests at 5,557,158. -/
theorem few_tests (κ : Key) (known salt) : let p := plan κ known salt; let X := profile κ
    apart p = ⟨5557121, 1377, 9, 18, 1⟩ ∧ (apart p).Bound (p.run X) ∧ (repeated batches (apart p)).Capped X ∧
    bound X (repeated batches (apart p)) (q ^ 11) 1 < 1 / 2 ^ 120 ∧ (counted p).tests = 5557158 := by
  intro p X
  have las : Fintype.card ((s : (design κ).setting.S) × (design κ).setting.Las s) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
  have nine : Fintype.card (design κ).setting.H = 9 := Fintype.card_fin 9
  have parts : SeedEngine.parts (design κ).setting.deep = 406 := (by decide : SeedEngine.parts 28 = 406)
  have last : p.prog.last = 151 := last_eq κ false 0
  obtain ⟨-, -, a, b, c, d, e⟩ := Proof.manyBatches _ p nine last.le (le_refl 28)
  obtain ⟨cap, lt, -⟩ := bound_small κ _ a b c d e
  exact ⟨by simp only [apart, nine, parts, last], Proof.apart _ X p (shape κ false 0), cap, lt,
    by simp only [counted, las, nine, parts, last]⟩
end ExactSeeds.Prep.Witness.Full
