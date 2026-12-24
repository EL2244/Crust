import Graupel.Adaptive.Keygen.Statement.RoundsBack
import Graupel.Statement.Costs
/-! # Part (b) on real messages: the calls of the solvers, and the size of the bound

Lean counts calls, and no time or memory. The limits on work in NetBackCosts, Wired and Rounds hold here too. The figures hold for
each value p of longRate up to the measured 2 ^ (-13), while Rare proves 1/39 alone. No claim ties the formula size to WayBack.
The paragraph on the gain in NetBackCosts holds here too: part (b) is worse than part (a) unless the engine's LWE advantages lie 4.3 to
6 bits under the key-only chance. The guesses stand under all powers, so the bound passes 1 from 2 ^ 252.7 calls of G at T = 2 and
from 2 ^ 249.7 at T = 128, and tapes fits coins for all 128 numbers, about 2 ^ 38 bytes (computed). -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Finset Function Common Graupel.Falls
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Links (guesses)

/-- The counts of the forger for each guess and of the run on dummy secrets, and the calls of the solvers to their problems. -/
def Costs : Prop := ∀ T N (J : Rounds.Joint N) loads (E : Evaluator) (F : Primitives E) c (A : Rounds.Adversary T J F) qH q M m,
  1 ≤ T → T ≤ N → N ≤ 128 → Rounds.Counted T J F A qH q M m →
  (∀ h, let B := forger T loads F c J h A; let S := After.central F T N B
    After.Bounded F T N B (qH + 6 * M) (M + 1) ∧ Asks (Back.toCircular c.late S) 1 ∧ Asks (Back.toOpening c.late S) 1 ∧
      ∀ i, Asks (Back.toLong c.late S i) (qH + 6 * M + 2 ^ 29 * (M + 2))) ∧
  (∀ s π who keep κ, After.Bounded F T N (dummy T loads F J s π who keep κ A) (qH + 3 * M) (M + 1)) ∧
  ∀ i, Asks (oblivious T loads F c J A i) (qH + 3 * M + 2 ^ 29 * (M + 2))

/-- The bound of WayBack at the two later counts for T = N, if the guesses cost g, the norm bit is 0 with chance p, both key-only
forgers win with chance x, the terms of the engine are their constants, and all other advantages are 0. -/
def size (T qH M : ℕ) (ε g p x : ℝ) : ℝ := let n := calls (qH + 6 * M) (M + 1); let k := 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ)
  Real.exp (T * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * T * (2 * g + T / 2 ^ 294 + soundnessError 1 + Moulin.Engine.factor 1 * (2 ^ (-135 : ℝ) + g +
    checks (qH + 6 * M) + price (bound n ε (0 + n / 2 ^ 256) 0 (Back.back ((p + 2 ^ (-20 : ℝ)) * k) (k / T + 0 + g + 2 * 2 ^ (-200 : ℝ))))))
/-- Up to 2 ^ 128 calls of G and 2 ^ 64 messages the guesses cost 2 ^ (-184) at most. For such guesses and 2 ^ 64 other moves, the size
with all advantages at 0 for 2 ^ 84 and for 2 ^ 128 calls, and at 2 ^ 84 calls for key-only chances of 2 ^ (-128) and of 2 ^ (-110). These chances lie under the estimates for lattice attacks at 2 ^ 84 calls (Searched in Graupel/Witness/LossSpec). -/
def Figures : Prop := (∀ q M m : ℕ, q ≤ 2 ^ 128 → M ≤ 2 ^ 64 → m ≤ 2 ^ 64 → Rounds.tosses q m + guesses q M ≤ 1 / 2 ^ 184) ∧
  ∀ g p, 0 ≤ g → g ≤ 1 / 2 ^ 184 → 0 ≤ p → p ≤ 2 ^ (-13 : ℝ) →
  ∀ y ∈ [(2, -127.7, -123.7, -124.7, -106.9), (17, -124.6, -120.7, -123.8, -106.9), (67, -122.7, -118.7, -122.4, -106.9),
      ((128 : ℕ), (-121.7 : ℝ), (-117.7 : ℝ), (-121.6 : ℝ), (-106.9 : ℝ))],
    let s (qH : ℕ) (x : ℝ) := size y.1 qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p x
    s (2 ^ 84) 0 ≤ 2 ^ y.2.1 ∧ s (2 ^ 128) 0 ≤ 2 ^ y.2.2.1 ∧ s (2 ^ 84) (2 ^ (-128 : ℝ)) ≤ 2 ^ y.2.2.2.1 ∧
      s (2 ^ 84) (2 ^ (-110 : ℝ)) ≤ 2 ^ y.2.2.2.2
end Graupel.Adaptive.Keygen.RoundsBack
