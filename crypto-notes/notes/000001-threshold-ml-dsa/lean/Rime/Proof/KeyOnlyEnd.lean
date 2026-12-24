import Common.Ladder.Main
import Common.Ladder.Proof.Older
/-! # Key-only forgery under a uniform key, in terms of stock ML-DSA-65

The proof of unforgeability ends with a forger that sees a uniform vector in place of the key. Its success is key-only
forgery of ML-DSA-65 up to one term of ML-DSA-65's own MLWE, with the low part of the key shown or hidden. -/
noncomputable section
namespace Rime
open Classical Finset Common Common.Ladder
/-- The probability of a forgery under the key of a uniform vector, of which the forger sees all. -/
def uniformForgery (D : KeyOnly World.rom) : ℝ := Pr do
  let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq)); let (m, s) ← D (a, t)
  pure ((← verify call ⟨a.1, a.2, high t⟩ m s) ∧ #{i | s.h i} ≤ 55)
theorem uniformForgery_full (D : KeyOnly World.rom) :
    uniformForgery D = World.rom.nma65 true D - World.rom.mlwe65 (toMlwe World.rom true 55 D) := by
  have a : World.rom.nma65 true D = World.rom.Pr (do
      let a ← World.rom.matrix; toMlwe World.rom true 55 D a (image a.2 (← sample Stock.key))) := rfl
  have b : uniformForgery D = World.rom.Pr (do let a ← World.rom.matrix; toMlwe World.rom true 55 D a (← sample (unif _))) :=
    (rom_pr _).symm
  rw [a, b]; unfold World.mlwe65 World.mlwe lwe World.Pr; ring
theorem uniformForgery_stock (D : KeyOnly World.rom) :
    uniformForgery D = World.rom.nma65 false (withRefill D) - World.rom.mlwe65 (toMlwe World.rom false 55 (withRefill D)) := by
  have := (Main.lowPart World.rom Stock.key 55 D).1
  rw [uniformForgery_full]; unfold World.nma65 World.mlwe65; linarith
end Rime
