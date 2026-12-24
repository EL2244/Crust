import Graupel.Adaptive.Keygen.Statement.NetBack
import Graupel.Statement.Costs
/-! # Part (b) on the lattice engine: the calls of the solvers, and the size of the bound

Lean counts calls, and no time or memory. The forger oblivious and the 32 T solvers for the trapdoors run the engine's code of all
parties on exact draws, read up to N sums at the pass, and do the work that BackCosts and Costs list. The limits on this work in
Costs hold here too, so the figures have content only for solvers that index their records. The figures hold for each
value p of longRate up to the measured 2 ^ (-13), while Rare proves 1/39 alone. They leave out the terms of real messages. As
written, looks at a pad that took the move cost 2 ^ 114 to 2 ^ 144 products at 2 ^ 84 looks and 2 ^ 158 to 2 ^ 188 at
2 ^ 128 (counted by hand). Reads needs longRate ≤ p, so it joins the figures only at the measured rate.

*Gain* (all computed, at T = N = 2, 17, 67 and 128 and 2 ^ 84 calls). For a key-only chance of 2 ^ (-128), part (a) has 2 ^ (-124.3),
2 ^ (-121.2), 2 ^ (-119.2) and 2 ^ (-118.3). At p = 1/39 part (b) has 2 ^ (-124.7), 2 ^ (-123.6), 2 ^ (-122.1) and 2 ^ (-121.3). The 32
new terms stand under all powers. If the engine's LWE advantages are as large as the key-only chance, part (b) is worse than part
(a), and it breaks even if they lie 4.3 to 6 bits under it. MLWE and SelfTargetMSIS lose 3.0 to 3.1 bits at p = 2 ^ (-13), where part (b) of Theorem B in
proofs/adaptive-graupel.md gives 1.25 and 2.45 at 17 of 25, by code/calc/security/adaptive-graupel-keys.py. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Graupel.Falls
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)

/-- The counts of the forger for each guess and of the run on dummy secrets, and the calls of the solvers to their problems. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Net.Padded.Adversary T N D F) qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → Net.Padded.Counted T N D F A qH M →
  (∀ h, let B := forger T N loads D F c n h A; let S := After.central F T N B
    After.Bounded F T N B (qH + 9 * M) (M + 1) ∧ Asks (Back.toCircular c.late S) 1 ∧ Asks (Back.toOpening c.late S) 1 ∧
      ∀ i, Asks (Back.toLong c.late S i) (qH + 9 * M + 2 ^ 29 * (M + 2))) ∧
  (∀ s π who keep κ, After.Bounded F T N (dummy T N loads D F n s π who keep κ A) (qH + 6 * M) (M + 1)) ∧
  ∀ i, Asks (oblivious T N loads D F c n A i) (qH + 6 * M + 2 ^ 29 * (M + 2))

/-- The bound of WayBack at the two later counts for T = N and one start of each party, if the norm bit is 0 with chance p, both
key-only forgers win with chance x, the terms of the engine are their constants, and all other advantages are 0. -/
def size (T qH M : ℕ) (ε p x : ℝ) : ℝ := let m := calls (qH + 9 * M) (M + 1); let k := 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ)
  Real.exp (T * 1 * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * T * (T / 2 ^ 294 + soundnessError 1 + Moulin.Engine.factor 1 * (1 * 2 ^ (-135 : ℝ) +
    checks (qH + 9 * M) + price (bound m ε (0 + m / 2 ^ 256) 0 (Back.back ((p + 2 ^ (-20 : ℝ)) * k) (k / T + 0 + (1 + 1) * 2 ^ (-200 : ℝ))))))
/-- The chance to forge is at most this size if the terms of WayBack have these values. -/
def Reads : Prop := ∀ T loads D (E : Evaluator) (F : Primitives E) (c : Count) (A : Net.Padded.Adversary T T D F) qH M ε p x,
  let k := 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ)
  2 ≤ T → T ≤ 128 → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Net.Padded.Counted T T D F A qH M →
  (∀ h : Net.Seat T, let ρ := Keygen.Program.rules T T (Net.rivals T h) 0 1
    let P := (Keygen.Program.draw (Net.alone T T F c h) T T (Net.rivals T h) 0).after Keygen.Program.layout
    let X := cell T T loads D F c 1 h A; let B := forger T T loads D F c 1 h A; let S := After.central F T T B
    P.trapdoorTerms ρ X ≤ T / 2 ^ 294 ∧ P.hidingTerms ρ X ≤ 2 ^ (-135 : ℝ) ∧ After.advCollision F T T B ≤ 0 ∧
    After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S ≤ 0 ∧
    advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
      (Back.longRate + 2 ^ (-20 : ℝ)) * Back.core c (Back.toLong c.late S) ≤ (p + 2 ^ (-20 : ℝ)) * k ∧
    ∑ g, Moulin.Engine.learning 16 Moulin.Engine.Q0 6 6 (toTrapdoor T T loads D F c 1 h g A) ≤ 0) →
  Back.core c (oblivious T T loads D F c 1 A) = k → Net.Padded.forge T T loads D F c 1 A ≤ size T qH M ε p x
/-- The size at 2 ^ 64 other moves: with all advantages at 0 for 2 ^ 84 and for 2 ^ 128 calls, and at 2 ^ 84 calls for key-only
chances of 2 ^ (-128) and of 2 ^ (-110). These chances lie under the estimates for lattice attacks at 2 ^ 84 calls (Searched in Graupel/Witness/LossSpec). -/
def Figures : Prop := ∀ p, 0 ≤ p → p ≤ 2 ^ (-13 : ℝ) →
  ∀ y ∈ [(2, -127.7, -123.7, -124.7, -106.9), (17, -124.6, -120.7, -123.8, -106.9), (67, -122.7, -118.7, -122.4, -106.9),
      ((128 : ℕ), (-121.7 : ℝ), (-117.7 : ℝ), (-121.6 : ℝ), (-106.9 : ℝ))],
    let s (qH : ℕ) (x : ℝ) := size y.1 qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) p x
    s (2 ^ 84) 0 ≤ 2 ^ y.2.1 ∧ s (2 ^ 128) 0 ≤ 2 ^ y.2.2.1 ∧ s (2 ^ 84) (2 ^ (-128 : ℝ)) ≤ 2 ^ y.2.2.2.1 ∧
      s (2 ^ 84) (2 ^ (-110 : ℝ)) ≤ 2 ^ y.2.2.2.2
end Graupel.Adaptive.Keygen.NetBack
