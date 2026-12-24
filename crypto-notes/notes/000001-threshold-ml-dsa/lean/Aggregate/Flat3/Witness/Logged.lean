import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Flat.Proof.Shape
import Aggregate.Flat3.Proof.Link
import Aggregate.Flat3.Statement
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

/-! # Flat Moraine at category 3: the listing against logs of the verifier -/

noncomputable section
namespace Aggregate.Flat3
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Flat

/-- For each run of draws: the words read before it with its nonce, the known words absorbed before it (`k` in the first
run), whether a nonce is tested, and the words drawn after the tested word. -/
def seen : ℕ × ℕ → List (Bool × ℕ) → List ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | k, (true, a) :: l, gs => seen (k.1 + a, k.2) l gs
  | k, (false, d) :: l, g :: gs => (k.1 + min g 1, k.2, min g 1, d - min g 1) :: seen (0, 0) l gs
  | _, _, _ => []

/-- Accepted runs of the Rust verifier: the byte, the counts of keys and signers, and all rounds, each with its count of
repeats. -/
def logged : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ × ℕ)) := [
  (134, 64, 43, [
    (1, 10, 2275, 0, 76), (1, 5, 0, 1, 131), (14, 20, 0, 0, 14), (4, 10, 0, 0, 5), (1, 449, 0, 1, 76),
    (6, 8, 0, 0, 4), (6, 16, 0, 0, 4), (1, 16, 0, 0, 8), (8, 16, 0, 0, 4), (1, 16, 0, 0, 8), (10, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (12, 16, 0, 0, 4), (1, 16, 0, 0, 8), (14, 16, 0, 0, 4), (1, 16, 0, 0, 8),
    (16, 16, 0, 0, 4), (1, 16, 0, 0, 8), (18, 16, 0, 0, 4), (1, 16, 0, 0, 8), (19, 8, 0, 0, 4), (1, 16, 0, 0, 4),
    (40, 8, 0, 0, 4), (1, 16, 0, 0, 8), (15, 16, 0, 0, 4), (1, 16, 0, 0, 8), (16, 8, 0, 0, 4), (1, 8, 0, 0, 44),
    (1, 0, 60, 0, 52), (1, 252, 0, 0, 16), (6, 16, 0, 0, 4), (1, 24, 0, 0, 4), (7, 8, 0, 0, 4), (5, 12, 0, 0, 4),
    (1, 16, 0, 0, 32), (19, 8, 0, 0, 4), (1, 12, 0, 0, 4), (19, 8, 0, 0, 4), (1, 8, 0, 0, 8), (1, 256, 0, 0, 8),
    (6, 8, 0, 0, 4), (1, 6, 0, 0, 4), (1, 5, 0, 1, 27), (4, 8, 0, 0, 4), (1, 2049, 0, 1, 23), (9, 8, 0, 0, 4)]),
  (136, 256, 171, [
    (1, 10, 3302, 0, 84), (1, 5, 0, 1, 149), (16, 20, 0, 0, 14), (4, 10, 0, 0, 5), (1, 897, 0, 1, 80),
    (6, 16, 0, 0, 4), (1, 16, 0, 0, 8), (8, 16, 0, 0, 4), (1, 16, 0, 0, 8), (10, 16, 0, 0, 4), (1, 16, 0, 0, 8),
    (12, 16, 0, 0, 4), (1, 16, 0, 0, 8), (14, 16, 0, 0, 4), (1, 16, 0, 0, 8), (16, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (18, 16, 0, 0, 4), (1, 16, 0, 0, 8), (20, 16, 0, 0, 4), (1, 16, 0, 0, 8), (20, 8, 0, 0, 4),
    (1, 16, 0, 0, 4), (44, 8, 0, 0, 4), (1, 16, 0, 0, 8), (16, 16, 0, 0, 4), (1, 16, 0, 0, 8), (17, 8, 0, 0, 4),
    (1, 8, 0, 0, 52), (1, 0, 76, 0, 60), (1, 252, 0, 0, 16), (8, 16, 0, 0, 4), (1, 24, 0, 0, 4), (7, 8, 0, 0, 4),
    (5, 12, 0, 0, 4), (1, 16, 0, 0, 32), (19, 8, 0, 0, 4), (1, 12, 0, 0, 4), (19, 8, 0, 0, 4), (1, 8, 0, 0, 8),
    (1, 256, 0, 0, 8), (6, 8, 0, 0, 4), (1, 6, 0, 0, 4), (1, 5, 0, 1, 30), (4, 8, 0, 0, 4), (1, 6, 0, 0, 4),
    (1, 5, 0, 1, 25), (3, 8, 0, 0, 4), (1, 1025, 0, 1, 20), (8, 8, 0, 0, 4)]),
  (138, 1024, 683, [
    (1, 10, 7410, 0, 92), (1, 5, 0, 1, 167), (18, 20, 0, 0, 14), (4, 10, 0, 0, 5), (1, 1793, 0, 1, 84),
    (8, 8, 0, 0, 4), (8, 16, 0, 0, 4), (1, 16, 0, 0, 8), (10, 16, 0, 0, 4), (1, 16, 0, 0, 8), (12, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (14, 16, 0, 0, 4), (1, 16, 0, 0, 8), (16, 16, 0, 0, 4), (1, 16, 0, 0, 8),
    (18, 16, 0, 0, 4), (1, 16, 0, 0, 8), (20, 16, 0, 0, 4), (1, 16, 0, 0, 8), (22, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (21, 8, 0, 0, 4), (1, 16, 0, 0, 4), (48, 8, 0, 0, 4), (1, 16, 0, 0, 8), (17, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (18, 8, 0, 0, 4), (1, 8, 0, 0, 60), (1, 0, 92, 0, 68), (1, 252, 0, 0, 16),
    (10, 16, 0, 0, 4), (1, 24, 0, 0, 4), (7, 8, 0, 0, 4), (5, 12, 0, 0, 4), (1, 16, 0, 0, 32), (19, 8, 0, 0, 4),
    (1, 12, 0, 0, 4), (19, 8, 0, 0, 4), (1, 8, 0, 0, 8), (1, 256, 0, 0, 8), (7, 8, 0, 0, 4), (1, 6, 0, 0, 4),
    (1, 5, 0, 1, 30), (4, 8, 0, 0, 4), (1, 6, 0, 0, 4), (1, 5, 0, 1, 21), (4, 8, 0, 0, 4), (1, 1025, 0, 1, 17),
    (8, 8, 0, 0, 4)]),
  (170, 1024, 1024, [
    (1, 10, 13466, 0, 92), (1, 5, 0, 1, 167), (18, 20, 0, 0, 14), (4, 10, 0, 0, 5), (1, 1793, 0, 1, 84),
    (8, 8, 0, 0, 4), (8, 16, 0, 0, 4), (1, 16, 0, 0, 8), (10, 16, 0, 0, 4), (1, 16, 0, 0, 8), (12, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (14, 16, 0, 0, 4), (1, 16, 0, 0, 8), (16, 16, 0, 0, 4), (1, 16, 0, 0, 8),
    (18, 16, 0, 0, 4), (1, 16, 0, 0, 8), (20, 16, 0, 0, 4), (1, 16, 0, 0, 8), (22, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (21, 8, 0, 0, 4), (1, 16, 0, 0, 4), (48, 8, 0, 0, 4), (1, 16, 0, 0, 8), (17, 16, 0, 0, 4),
    (1, 16, 0, 0, 8), (18, 8, 0, 0, 4), (1, 8, 0, 0, 60), (1, 0, 92, 0, 68), (1, 252, 0, 0, 16),
    (10, 16, 0, 0, 4), (1, 24, 0, 0, 4), (7, 8, 0, 0, 4), (5, 12, 0, 0, 4), (1, 16, 0, 0, 32), (19, 8, 0, 0, 4),
    (1, 12, 0, 0, 4), (19, 8, 0, 0, 4), (1, 8, 0, 0, 8), (1, 256, 0, 0, 8), (7, 8, 0, 0, 4), (1, 6, 0, 0, 4),
    (1, 5, 0, 1, 30), (4, 8, 0, 0, 4), (1, 6, 0, 0, 4), (1, 5, 0, 1, 21), (4, 8, 0, 0, 4), (1, 1025, 0, 1, 17),
    (8, 8, 0, 0, 4)])]

/-- The listing reads, absorbs, tests and draws as the logged runs do, from the first message to the last round. -/
theorem as_logged : ∀ x ∈ logged, ∀ y ∈ systems.lookup x.1,
    seen (10, 10 + (x.2.1 + 63) / 64 + 8 * x.2.2.1 + y.digestWords) (y.before.map shape)
        (firstGrinds nine five (digestOf y 0 0 (fun _ => []) 0 [])) ++
      seen (0, (absorbed y.n ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩).length) (y.after.map shape)
        (secondGrinds (pub (y.n, y.r, []) 0 (fun _ => []) 0) ++ openGrinds y) =
      x.2.2.2.flatMap fun r => List.replicate r.1 r.2 := by
  decide +kernel

end Aggregate.Flat3
