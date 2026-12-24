import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Flat.Proof.RingField
import Aggregate.Flat.Proof.Shape
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Common.Hops.Proof.Eval
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Threshold.Proof.Fixed
import Common.Tools.GaussMeasure
import Common.Tools.Same
import Fips204.Proof.Number
import Fips204.Proof.Ring
import Quantum.Extract.Proof.CellsBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut

/-! # Flat Moraine: the listing against logs of the verifier -/

noncomputable section
namespace Aggregate.Flat
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Reader

/-- For each run of draws: the words read before it, its grinding value, and the words drawn beside a tested word. -/
def seen : List (Bool × ℕ) → List ℕ → List (ℕ × ℕ × ℕ)
  | (true, a) :: (false, d) :: l, g :: gs => (a, g, d - min g 1) :: seen l gs
  | (false, d) :: l, g :: gs => (0, g, d - min g 1) :: seen l gs
  | _, _ => []
/-- A log gives bytes with the bits of all nonces, and the rounds between the first halves and the opening, each with
its count of repeats. Each system of `Z` is logged, and reads, grinds and draws as its log says. -/
def Suite.AsLogged (Z : Suite) (log : List (List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ))) : Prop :=
  ∀ y ∈ Z.systems, ∃ x ∈ log, seen ((Z.steps y.2).map shape) (Z.grinds y.2) = x.2.flatMap (fun r => List.replicate r.1 r.2) ∧
    (y.1, ((Z.grinds y.2 ++ y.2.2.2.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
      List.replicate (lastVars (y.2.1 + 13) y.2.2.2) (powG 2)).map width).sum) ∈ x.1

/-- Accepted runs of the Rust verifier. -/
def logged : List (List (ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)) := [
  ([(230, 5806), (231, 5810)], [
    (1, 0, 8, 36), (1, 0, 8, 48), (14, 6, 6, 6), (1, 192, 18, 36), (5, 4, 16, 2), (1, 8, 16, 4), (6, 8, 16, 2),
    (1, 16, 16, 6), (8, 8, 16, 2), (1, 16, 16, 6), (10, 8, 16, 2), (1, 16, 16, 6), (12, 8, 16, 2), (1, 16, 16, 6),
    (14, 8, 16, 2), (1, 16, 16, 6), (16, 8, 16, 2), (1, 16, 16, 6), (18, 8, 16, 2), (1, 16, 16, 6), (19, 4, 16, 2),
    (1, 10, 16, 2), (40, 4, 16, 2), (1, 8, 16, 6), (15, 8, 16, 2), (1, 16, 16, 4), (1, 0, 18, 20), (1, 0, 19, 26),
    (1, 126, 21, 6), (6, 8, 16, 2), (1, 10, 16, 2), (7, 4, 16, 2), (5, 6, 16, 2), (1, 8, 16, 16), (19, 4, 16, 2),
    (1, 6, 16, 2), (20, 4, 16, 2), (1, 128, 17, 12)]),
  ([(232, 6411), (233, 6444)], [
    (2, 0, 8, 48), (16, 6, 6, 6), (1, 384, 18, 38), (6, 8, 16, 2), (1, 16, 16, 6), (8, 8, 16, 2), (1, 16, 16, 6),
    (10, 8, 16, 2), (1, 16, 16, 6), (12, 8, 16, 2), (1, 16, 16, 6), (14, 8, 16, 2), (1, 16, 16, 6), (16, 8, 16, 2),
    (1, 16, 16, 6), (18, 8, 16, 2), (1, 16, 16, 6), (20, 8, 16, 2), (1, 16, 16, 6), (20, 4, 16, 2), (1, 10, 16, 2),
    (44, 4, 16, 2), (1, 8, 16, 6), (16, 8, 16, 2), (1, 16, 16, 4), (1, 0, 18, 24), (1, 0, 19, 30), (1, 126, 21, 6),
    (8, 8, 16, 2), (1, 10, 16, 2), (7, 4, 16, 2), (5, 6, 16, 2), (1, 8, 16, 16), (19, 4, 16, 2), (1, 6, 16, 2),
    (20, 4, 16, 2), (1, 128, 17, 12)]),
  ([(234, 7199)], [
    (1, 0, 8, 60), (1, 0, 8, 48), (18, 6, 6, 6), (1, 768, 18, 40), (7, 4, 16, 2), (1, 8, 16, 4), (8, 8, 16, 2),
    (1, 16, 16, 6), (10, 8, 16, 2), (1, 16, 16, 6), (12, 8, 16, 2), (1, 16, 16, 6), (14, 8, 16, 2), (1, 16, 16, 6),
    (16, 8, 16, 2), (1, 16, 16, 6), (18, 8, 16, 2), (1, 16, 16, 6), (20, 8, 16, 2), (1, 16, 16, 6), (22, 8, 16, 2),
    (1, 16, 16, 6), (21, 4, 16, 2), (1, 10, 16, 2), (48, 4, 16, 2), (1, 8, 16, 6), (17, 8, 16, 2), (1, 16, 16, 4),
    (1, 0, 18, 28), (1, 0, 19, 34), (1, 126, 21, 6), (10, 8, 16, 2), (1, 10, 16, 2), (7, 4, 16, 2), (5, 6, 16, 2),
    (1, 8, 16, 16), (19, 4, 16, 2), (1, 6, 16, 2), (20, 4, 16, 2), (1, 128, 17, 12)]),
  ([(235, 7220)], [
    (1, 0, 8, 60), (1, 0, 8, 48), (18, 6, 6, 6), (1, 384, 18, 38), (6, 8, 16, 2), (1, 16, 16, 6), (8, 8, 16, 2),
    (1, 16, 16, 6), (10, 8, 16, 2), (1, 16, 16, 6), (12, 8, 16, 2), (1, 16, 16, 6), (14, 8, 16, 2), (1, 16, 16, 6),
    (16, 8, 16, 2), (1, 16, 16, 6), (18, 8, 16, 2), (1, 16, 16, 6), (20, 8, 16, 2), (1, 16, 16, 6), (22, 8, 16, 2),
    (1, 16, 16, 6), (22, 4, 16, 2), (1, 10, 16, 2), (48, 4, 16, 2), (1, 8, 16, 6), (18, 8, 16, 2), (1, 16, 16, 4),
    (1, 0, 18, 28), (1, 0, 19, 34), (1, 126, 21, 6), (10, 8, 16, 2), (1, 10, 16, 2), (7, 4, 16, 2), (5, 6, 16, 2),
    (1, 8, 16, 16), (19, 4, 16, 2), (1, 6, 16, 2), (20, 4, 16, 2), (1, 128, 17, 12)])]

theorem as_logged : plain.AsLogged logged := by unfold Suite.AsLogged; decide +kernel

end Aggregate.Flat
