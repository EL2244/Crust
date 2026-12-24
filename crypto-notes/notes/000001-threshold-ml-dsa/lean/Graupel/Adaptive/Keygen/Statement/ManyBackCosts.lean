import Graupel.Adaptive.Keygen.Statement.ManyBack
import Graupel.Statement.Costs
/-! # Part (b) for many key generations: the calls of the solvers, and the size of the bound

Lean counts calls, and no time or memory. Each solver does the work that NetBackCosts lists, and it also runs all other sessions
with their pads. A step of signing in another session costs 2 ^ 14 calls at most. The limits on work in Costs, Many and
NetBackCosts hold here too. The figures hold for each value p of longRate up to the measured 2 ^ (-13), while Rare proves 1/39
alone. They leave out the terms of real messages. No claim ties size to WayBack, and 2 ^ 40 starts would take about 2 ^ 202
table draws by rejection (computed). -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common Graupel.Falls
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)

/-- The counts of the forger for each pair (h, m) and of the run on dummy secrets, and the calls of the solvers to their problems. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (A : Adversary T N D F) qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → Counted T N D F A qH M → let q := qH + 16400 * M
  (∀ h m, let B := forger T N loads D F c n h m A; let S := After.central F T N B
    After.Bounded F T N B q (M + 1) ∧ Asks (Back.toCircular c.late S) 1 ∧ Asks (Back.toOpening c.late S) 1 ∧
      ∀ i, Asks (Back.toLong c.late S i) (q + 2 ^ 29 * (M + 2))) ∧
  (∀ s π who pick keep κ, After.Bounded F T N (dummy T N loads D F c n s π who pick keep κ A) q (M + 1)) ∧
  ∀ k i, Asks (oblivious T N loads D F c n k A i) (q + 2 ^ 29 * (M + 2))

/-- The bound of WayBack at the two later counts for T = N and n starts of each party, if the norm bit is 0 with chance p, all
key-only forgers win with chance x, the terms of the engine are their constants, and all other advantages are 0. -/
def size (T n qH M : ℕ) (ε p x : ℝ) : ℝ :=
  let q := qH + 16400 * M; let m := calls q (M + 1); let k := 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ)
  Real.exp (T * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * (T * n) * (T / 2 ^ 294 + soundnessError 1 + Moulin.Engine.factor 1 *
    (2 ^ (-135 : ℝ) + checks q + price (bound m ε (0 + m / 2 ^ 256) 0
      (Back.back ((p + 2 ^ (-20 : ℝ)) * k) ((∑ _j ∈ range n, k) / (T * n) + 0 + 2 * 2 ^ (-200 : ℝ))))))
/-- For up to 2 ^ 40 starts and 2 ^ 64 other moves, the size is at most n times these figures: with all advantages at 0 for 2 ^ 84
and for 2 ^ 128 calls, and at 2 ^ 84 calls for key-only chances of 2 ^ (-128) and of 2 ^ (-110). These chances lie under the estimates for lattice attacks at 2 ^ 84 calls (Searched in Graupel/Witness/LossSpec). -/
def Figures : Prop := ∀ p, 0 ≤ p → p ≤ 2 ^ (-13 : ℝ) → ∀ n : ℕ, n ≤ 2 ^ 40 →
  ∀ y ∈ [(2, -127.7, -123.7, -124.7, -106.9), (17, -124.6, -120.7, -123.8, -106.9), (67, -122.7, -118.7, -122.4, -106.9),
      ((128 : ℕ), (-121.7 : ℝ), (-117.7 : ℝ), (-121.6 : ℝ), (-106.9 : ℝ))],
    let s (qH : ℕ) (x : ℝ) := size y.1 n qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) p x
    s (2 ^ 84) 0 ≤ n * 2 ^ y.2.1 ∧ s (2 ^ 128) 0 ≤ n * 2 ^ y.2.2.1 ∧ s (2 ^ 84) (2 ^ (-128 : ℝ)) ≤ n * 2 ^ y.2.2.2.1 ∧
      s (2 ^ 84) (2 ^ (-110 : ℝ)) ≤ n * 2 ^ y.2.2.2.2
end Graupel.Adaptive.Keygen.ManyBack
