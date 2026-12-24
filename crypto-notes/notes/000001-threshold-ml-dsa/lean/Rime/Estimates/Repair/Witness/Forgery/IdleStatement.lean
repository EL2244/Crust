import Rime.Estimates.Repair.Statement.ForgeryClosed
import Rime.Estimates.Repair.Statement.IdentityClosed
import Rime.Estimates.Repair.Statement.Slip
import Rime.Estimates.Repair.Witness.Idle.Spec
import Rime.Proof.End.Table
/-! # Keys from seeds and repair: the closed bound on the forgery game can be small

With all advantages at 0, at 2^128 hash calls, 2^92 moves and T - 1 corrupt parties, the right side of the hedged
closed form for one honest party lies under a printed power of two. The adversary makes no call and no move, and the
primitives are toys, so the values show what the counts cost and are no security level. -/
open Rime.Estimates.Repair.Identity
noncomputable section
namespace Rime.Estimates.Repair.Model.Idle
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Estimates.Bound (Fit)
open Rime.Model.Identity (Rarely)
open Rime.Model.Closed (eps)
open Rime.Estimates.Repair.Closed (nothing side size printed)
/-- With g counted runs, the given number of runs in all and each count of repair at m, the premises of the hedged closed
form hold together, and its right side for one party, with the term that the spread 2^-256 gives to slip, is at most
2^-x. -/
def At (ρ : Row) (g runs m x : ℕ) : Prop :=
  ∃ (W : World ρ.n) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (w : Encoding.Wire (setting ρ W)) (f : Forgery (setting ρ W)),
    let k : Counts := ⟨runs, g, 2 ^ 92, 2 ^ 68, 2 ^ 64, m, m, m, m, m⟩; letI := k.caps
    let A : Player (both (code w)) := fun _ => .ret f; let ε := eps (Closed.size ρ (2 ^ 128) (2 * 2 ^ 92))
    (#W.C + 1 = ρ.t ∧ W.qG = g ∧ W.qRun = runs) ∧ Fit C' ld ∧ Closed.Capped W ∧ k.Under W ∧ Wired w ∧ Rarely W.identity 0 ∧
    (Slip.fails W.kem = 0 ∧ Slip.Spread W.kem (1 / 2 ^ 256)) ∧ (∀ i, Law.Calls Sum.isLeft (A i) (2 ^ 128)) ∧
    Sends Sum.isLeft A (2 ^ 92) ∧ ∀ d c, (∀ h, Identity.Covers (W := counting W h) d C' ld c (inner h A) ε nothing) ∧
      Identity.Covers d C' ld c (Reductions.direct (inBoth A)) ε nothing ∧
      side ρ W c ε nothing + added ρ W (2 * 2 ^ 92) 0 ε +
        k.keys * k.perKey * (ρ.n * k.restores + k.perKey) / 2 ^ 256 ≤ 1 / 2 ^ x
/-- At one counted run and counts of repair at 16, x is 117, 115, 109 and 106 for N up to 5, 7, 9 and 10. At 2^24 runs and
counts of repair at 2^24, x is 76, 74, 68 and 65. -/
def Claims : Prop := ∀ ρ ∈ rows, At ρ 1 ρ.n 16 (printed ρ).1 ∧ At ρ (2 ^ 24) (2 ^ 24) (2 ^ 24) (printed ρ).2
end Rime.Estimates.Repair.Model.Idle
