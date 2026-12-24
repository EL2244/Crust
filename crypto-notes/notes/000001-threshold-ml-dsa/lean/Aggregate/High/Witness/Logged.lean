import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Flat.Proof.Shape
import Aggregate.Flat3.Proof.Fields
import Aggregate.High.Statement.Rounds
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Same
import Fips204.Proof.Number
import Fips204.Proof.Ring
import Quantum.Extract.Proof.CellsBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut

/-! # The outer proof near category 3: the listing against logs of the verifier -/

noncomputable section
namespace Aggregate.High
open Aggregate.Iop Aggregate.Iop.WordReading

/-- For each run of draws: the words absorbed before it with its nonce (`k` so far), whether a nonce is tested, and the
words drawn after the tested word. The last entry holds the words absorbed after the last draw. -/
def seen : ℕ → List (Bool × ℕ) → List ℕ → List (ℕ × ℕ × ℕ)
  | k, (true, a) :: l, gs => seen (k + a) l gs
  | k, (false, d) :: l, g :: gs => (k + min g 1, min g 1, d - min g 1) :: seen 0 l gs
  | k, _, _ => [(k, 0, 0)]

/-- Accepted runs of the Rust verifier: the byte and all rounds, each with its count of repeats. -/
def logged : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (61, [(1, 2322, 0, 4), (1, 5, 1, 75), (6, 7, 1, 3), (3, 10, 1, 3), (3, 7, 1, 3), (9, 10, 1, 3), (3, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (14, 7, 1, 3), (1, 192, 0, 36), (13, 8, 0, 4), (5, 12, 0, 4), (1, 12, 0, 24), (6, 8, 0, 4), (1, 6, 0, 4),
    (1, 5, 1, 20), (5, 8, 0, 4), (1, 2049, 1, 13), (9, 8, 0, 4)]),
  (63, [(1, 2322, 0, 4), (1, 5, 1, 75), (6, 7, 1, 3), (3, 10, 1, 3), (3, 7, 1, 3), (9, 10, 1, 3), (3, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (14, 7, 1, 3), (1, 192, 0, 36), (13, 8, 0, 4), (5, 12, 0, 4), (1, 12, 0, 24), (6, 8, 0, 4), (1, 6, 0, 4),
    (1, 5, 1, 23), (5, 8, 0, 4), (1, 2049, 1, 13), (9, 8, 0, 4)]),
  (93, [(1, 2338, 0, 4), (1, 5, 1, 75), (6, 7, 1, 3), (3, 10, 1, 3), (3, 7, 1, 3), (9, 10, 1, 3), (3, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (14, 7, 1, 3), (1, 192, 0, 36), (14, 8, 0, 4), (5, 12, 0, 4), (1, 12, 0, 24), (6, 8, 0, 4), (1, 6, 0, 4),
    (1, 5, 1, 20), (5, 8, 0, 4), (1, 2049, 1, 13), (9, 8, 0, 4)]),
  (95, [(1, 2338, 0, 4), (1, 5, 1, 75), (6, 7, 1, 3), (3, 10, 1, 3), (3, 7, 1, 3), (9, 10, 1, 3), (3, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (9, 10, 1, 3), (15, 7, 1, 3), (1, 16, 1, 3),
    (14, 7, 1, 3), (1, 192, 0, 36), (14, 8, 0, 4), (5, 12, 0, 4), (1, 12, 0, 24), (6, 8, 0, 4), (1, 6, 0, 4),
    (1, 5, 1, 23), (5, 8, 0, 4), (1, 2049, 1, 13), (9, 8, 0, 4)])]

/-- At each system the listing reads, grinds and draws as the logged run does, and four words follow the last draw. -/
theorem as_logged : logged.map Prod.fst = systems.map Prod.fst ∧ ∀ r ∈ logged, ∀ s ∈ systems.lookup r.1, let y := s.2
    seen (44 + 4 * (y.MU + y.M + 6) + 2 ^ s.1 / 64 + 2091 + 7)
      ((frontSteps y.ly ++ upSteps y ++ endSteps y).map Flat.shape) (nonces y ++ List.replicate y.plan.c₁.n 0) =
      (r.2.flatMap fun x => List.replicate x.1 x.2) ++ [(4, 0, 0)] := by
  decide +kernel

end Aggregate.High
