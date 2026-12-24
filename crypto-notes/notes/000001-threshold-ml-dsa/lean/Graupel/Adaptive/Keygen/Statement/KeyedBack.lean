import Graupel.Adaptive.Keygen.Statement.RoundsBack
import Graupel.Adaptive.Keygen.Statement.Made
/-! # Part (b) on real messages in all rounds, under keys

The adversary that RoundsKeyed names reads tags of honest pairs only under keys of the coordinator, and it gives such keys only for
fallen peers. So the claim of RoundsBack holds for it, and the terms for keys are paid once. The claim is for one start of each
party and one committee, with ideal keys of pairs or with keys from the KEM. It is a coarser form of part (b) of Theorem B in proofs/adaptive-graupel.md.

*Limits.* Those of RoundsKeyed, Made and RoundsBack hold here, but for the premise on tags and the lines on missing keys. On the
specified digest two calls put the term for collisions at 1. The trapdoors are paid T times and the guesses 4 T times. No figures or joined
counts are stated. With the key-only chances and the advantages against the KEM at 2 ^ (-128), the others at 0 and 2 ^ 84 calls,
part (b) gains 0.3, 0.4, 0.1 and 0.1 bits at T = N = 2, 17, 67 and 128, by answered attempts and at the proved rate 3/4 of the key test, since the terms for the
KEM reach 2 ^ (-114) at N = 128
(computed). For the key this value lies under the estimates for lattice attacks at 2 ^ 84 calls (Searched in Graupel/Witness/LossSpec). If the engine's LWE advantages are as large, it is worse than part (a). No witness plays the run on dummy secrets. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.KeyedBack
open Common Graupel.Falls
open RoundsKeyed (joint unkeyed)
open RoundsBack (Terms)
/-- **Part (b) under keys**, with x for the generator's term and y for the chance of both key-only forgers. -/
def WayBackWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  RoundsKeyed.Always fun T N J m loads E F c n A qH q qF M m' => ∀ ε e e' a₀ a₁ a₂ a₃, let X := unkeyed T J m F A
  n = 1 → 2 ≤ T → T ≤ N → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Terms T loads F c (joint J m) x y X e e' a₀ a₁ a₂ a₃ →
  RoundsKeyed.forge T J m loads F c n A ≤ RoundsKeyed.keyTerms T J m loads F c n A qF +
    RoundsBack.limit T loads F c (joint J m) y X qH q M m' ε e e' a₀ a₁ a₂ a₃
def WayBack : Prop := WayBackWith (advantage Graupel.generator) (World.rom.nma65 true)
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, WayBackWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → WayBackWith x (advStock passes pre S)
/-- **Part (b) with keys from the KEM.** -/
def MadeWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  Made.Always fun T N J loads E F c n _ _ _ κ A qH q qF qK M m' => ∀ ε e e' a₀ a₁ a₂ a₃,
  let Y := Made.unmade T J F n κ A; let X := unkeyed T J _ F Y
  n = 1 → 2 ≤ T → T ≤ N → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Terms T loads F c (joint J _) x y X e e' a₀ a₁ a₂ a₃ →
  Made.forge T J loads F c n κ A ≤ Made.kemTerms T J loads F n κ A qK + RoundsKeyed.keyTerms T J _ loads F c n Y qF +
    RoundsBack.limit T loads F c (joint J _) y X qH q M m' ε e e' a₀ a₁ a₂ a₃
def FromKem : Prop := MadeWith (advantage Graupel.generator) (World.rom.nma65 true)
def FromKemStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, MadeWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → MadeWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen.KeyedBack
