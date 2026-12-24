import Graupel.Adaptive.Keygen.Statement.Back
import Graupel.Statement.Costs
/-! # Key generation under adaptive corruption, part (b): the calls of the solvers, and the size of the bound

Lean counts calls, and no time or memory. The forger oblivious runs the code of all parties on exact draws, and the layers of
Adaptive.Keys below it, with the work that Statement.Costs names. The forger toLong draws sk up to 2 ^ 20 times and squares
each draw. The proof in proofs/adaptive-graupel.md takes 2 ^ (-13) for longRate from 40,000 measured draws, and the figures below hold for each value p up
to this one. Rare has the proved bound 1/39 with its figures. The figure 2 ^ (-130.91) is that of the circuit's noise analysis. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Graupel.Falls
open Graupel.Keygen.Whole (checks price)

/-- The counts of the forger for each guess and of the run on dummy secrets, and the calls of the four new solvers. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Pads.Adversary T N D F) qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → Pads.Counted T N D F A qH M →
  (∀ h, let B := forger T N loads D F c h A; let S := After.central F T N B
    After.Bounded F T N B (qH + 9 * M) (M + 1) ∧ Asks (toCircular c.late S) 1 ∧ Asks (toOpening c.late S) 1 ∧
      ∀ i, Asks (toLong c.late S i) (qH + 9 * M + 2 ^ 29 * (M + 2))) ∧
  (∀ κ, After.Bounded F T N (dummy T N loads D F κ A) (qH + 6 * M) (M + 1)) ∧
  ∀ i, Asks (oblivious T N loads D F c A i) (qH + 6 * M + 2 ^ 29 * (M + 2))

/-- The bound of WayBack at the two later counts, if the norm bit is 0 with chance p, both key-only forgers win with chance x,
and all other advantages are 0. -/
def size (T qH M : ℕ) (ε p x : ℝ) : ℝ := let n := calls (qH + 9 * M) (M + 1); let k := 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ)
  Real.exp (2 ^ (-70 : ℝ)) * T * (checks (qH + 9 * M) + price (bound n ε (0 + n / 2 ^ 256) 0 (back ((p + 2 ^ (-20 : ℝ)) * k) (k / T))))
/-- The bound of part (a) with pads, if each of its T key-only forgers wins with chance x and all other advantages are 0. -/
def guessed (T qH M : ℕ) (ε x : ℝ) : ℝ := let n := calls (qH + 9 * M) (M + 1)
  T * (checks (qH + 9 * M) + price (bound n ε (0 + n / 2 ^ 256) 0 (2 ^ (1.21 : ℝ) * x)))
/-- The size at 2 ^ 64 other moves with all advantages at 0, for 2 ^ 84 and for 2 ^ 128 calls. -/
def AtZero : Prop := ∀ p, 0 ≤ p → p ≤ 2 ^ (-13 : ℝ) →
  ∀ y ∈ [(2, -128.1, -123.7), (17, -125, -120.6), (67, -123, -118.6), ((128 : ℕ), (-122.1 : ℝ), (-117.7 : ℝ))],
    size y.1 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ y.2.1 ∧ size y.1 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ y.2.2
/-- The size at 2 ^ 84 calls for key-only chances of 2 ^ (-128) and of 2 ^ (-110). In the second case it hardly reads T. These chances lie under the estimates for lattice attacks at 2 ^ 84 calls (Searched in Graupel/Witness/LossSpec). -/
def Gains : Prop := ∀ p, 0 ≤ p → p ≤ 2 ^ (-13 : ℝ) →
  ∀ y ∈ [(2, -124.7, -106.9), (17, -123.9, -106.9), (67, -122.7, -106.9), ((128 : ℕ), (-121.9 : ℝ), (-106.9 : ℝ))],
    size y.1 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ y.2.1 ∧
      size y.1 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ y.2.2
/-- The bound of part (a) is at least T times the term on the key. At 2 ^ (-128) this passes the figures of Gains for 17, 67
and 128, and not for 2. -/
def Before : Prop := ∀ (T qH M : ℕ) (ε x : ℝ), 0 ≤ ε → 0 ≤ x → x ≤ 1 / 4 → T * (2 ^ (1.21 : ℝ) * x) ≤ guessed T qH M ε x
def Figures : Prop := AtZero ∧ Gains ∧ Before
end Graupel.Adaptive.Keygen.Back
