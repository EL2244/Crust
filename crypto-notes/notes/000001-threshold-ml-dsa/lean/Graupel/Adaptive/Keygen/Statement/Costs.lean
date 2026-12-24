import Graupel.Adaptive.Keygen.Statement.Claim
/-! # Graupel with no dealer under adaptive corruption: the calls of the solvers, and the size of the bound

Lean counts calls, and no time or memory. Each solver runs the adversary once, under three layers. The layer guess runs the
code of all parties but one, with the test on loading as given and with the draws from the tape. The layer toIdeal does
the work of the static reduction (Keygen.Whole.Statement.Claim, about 2 ^ 51 products of exact reals by estimate), and at each
fall it forms 60 sums of 15,360 products. The layer exchange draws the table's seed given ρ. With a table of
the map on unit vectors the weights of the digit sums take up to 2 ^ 60 products at each party. As written, the lists that guess fetches take 2 ^ 84 in all, and fresh streams 2 ^ 109 values at
2 ^ 84 calls and 2 ^ 153 at 2 ^ 128 (counted by hand). The tape and the test on loading may be any functions, so the terms have
content only if both are programs. The test before the choice always passes (Keygen.Whole.Main.chooses).

Below these lie the layers of Adaptive.Keys.Statement.Costs, with the work that this file and Adaptive.Whole.Statement.Costs list.
As written, they search their records at each oracle call. This passes the core-SVP price of ML-DSA-65 from about 2 ^ 106 calls on, or from
about 2 ^ 74 to 2 ^ 76 calls in bytes hashed. So the figures at both counts have content only for solvers that index their
records and keep their digests, which no claim writes.

The figure 2 ^ (-130.91) for the evaluator's error is that of the circuit's noise analysis. At T = 2, 17 and 67 part (a) of Theorem B in
proofs/adaptive-graupel.md gives, by code/calc/security/adaptive-graupel-keys.py, 2 ^ (-127.8), 2 ^ (-124.7) and 2 ^ (-122.8) for few calls, and 2 ^ (-124.6), 2
^ (-122.1) and 2 ^ (-120.2) at
2 ^ 128 calls. Its figures also hold the terms of the engine and of real messages, which the figures here leave out. The bound
passes 1 from 2 ^ 252.2 calls at T = 2 and from 2 ^ 246.2 at T = 128 (computed). A search among challenges (an estimate) voids a bound on forgery once T times calls near 2^226. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Keygen.Whole (checks price)
set_option exponentiation.threshold 500 in
/-- The calls of each solver to its problem, for each guess h. -/
def Solvers : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N loads D F c) qH M h,
  1 ≤ T → T ≤ N → N ≤ 128 → Counted T N loads D F c A qH M →
  let B := forger T N loads D F c h A; let S := After.central F T N B; let n := qH + 6 * M + 2 ^ 29 * (M + 2)
  Asks ((After.Ideal.toOpening c.late).run S ()) 1 ∧ Asks ((After.Ideal.toCircular c.late).run S ()) 1 ∧
  Asks ((After.toBlocks c.late After.drawn).run (After.tableless After.drawn S) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Centre.reduction (Sign.setup caps Graupel.engine) m).run
    ((After.toLock c.late After.drawn).run (After.freshBlocks After.drawn S)) ()) (2 ^ 60 * 768 * 64)) ∧
  (∀ x, Asks ((After.toForger c.late After.drawn).run ((After.toStatic After.drawn).run (After.freshBlocks After.drawn S)) x) n) ∧
  Standard.Few (After.Solver.forger After.drawn F T N c.late) (After.Solver.generator After.drawn F T N c.late) B (n + 4)

/-- The bound of Unforgeable if all advantages are 0. -/
def size (T qH M : ℕ) (ε : ℝ) : ℝ := let n := calls (qH + 6 * M) (M + 1)
  T * (checks (qH + 6 * M) + price (bound n ε (n / 2 ^ 256) 0 0))
/-- The sum in Unforgeable is this size if, for each guess, no collision is found and the other advantages are 0. -/
def Reads : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N loads D F c) (qH M : ℕ) ε, T ≤ 128 →
  (∀ h, let B := forger T N loads D F c h A; let S := After.central F T N B
    After.advCollision F T N B = 0 ∧ After.Ideal.table c.late S = 0 ∧ After.advGenerator c.late After.drawn S = 0 ∧
      After.advLock c.late After.drawn S = 0 ∧ After.advForgery c.late After.drawn S = 0) →
  ∑ h : Party with h.val < T, (checks (qH + 6 * M) +
    price (After.limit F T N (forger T N loads D F c h A) After.drawn After.Ideal.table c.late ε (qH + 6 * M) (M + 1))) = size T qH M ε
/-- The size at 2 ^ 64 other moves, for 2 ^ 84 and for 2 ^ 128 calls of oracles and streams. -/
def Small : Prop := ∀ x ∈ [(2, -128.3, -123.8), (17, -125.2, -120.7), (67, -123.2, -118.7), ((128 : ℕ), (-122.3 : ℝ), (-117.8 : ℝ))],
  size x.1 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ 2 ^ x.2.1 ∧ size x.1 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) ≤ 2 ^ x.2.2
/-- The MAC check alone keeps the size above T 2 ^ (-130.8), and the bound says nothing once the calls are enough to guess a
key of the PRF. -/
def Limits : Prop := (∀ (T qH M : ℕ) ε, 0 ≤ ε → T * 2 ^ (-130.8 : ℝ) ≤ size T qH M ε) ∧ ∀ T, 1 ≤ T → 1 ≤ size T (2 ^ 255) 0 0
def Figures : Prop := Reads ∧ Small ∧ Limits
end Graupel.Adaptive.Keygen
