import Graupel.Adaptive.Keygen.Statement.BackCosts
/-! # Key generation under adaptive corruption, part (b): the size is that of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Common Graupel.Falls
/-- At the two later counts, let p bound the chance of a norm bit 0 and x the chances of both key-only forgers, and let all other
advantages be 0. Then the chance of a forgery is at most size. The bound on longRate is proved for p ≥ 1/39, so this joins the
figures of Rare, and those of BackCosts only at the measured rate. -/
def Reads : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) (c : Count) (A : Pads.Adversary T N D F) qH M ε p x,
  c.late → 2 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Pads.Counted T N D F A qH M → longRate ≤ p →
  (∀ h : Party, h.val < T → let B := forger T N loads D F c h A; let S := After.central F T N B
    After.advCollision F T N B = 0 ∧ After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S = 0 ∧
    advantage IdealKeygen.circular (toCircular c.late S) + advantage IdealKeygen.openingLwe (toOpening c.late S) = 0 ∧
    World.rom.nma65 true (toLong c.late S) ≤ x) →
  World.rom.nma65 true (oblivious T N loads D F c A) ≤ x → Pads.forge T N loads D F c A ≤ size T qH M ε p x
end Graupel.Adaptive.Keygen.Back
