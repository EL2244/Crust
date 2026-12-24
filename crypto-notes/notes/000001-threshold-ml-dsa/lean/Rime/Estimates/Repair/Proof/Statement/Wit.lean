import Rime.Estimates.Repair.Proof.Statement
import Rime.Estimates.Repair.Witness.Live.Spec
/-! # Suites 7 and 11: the premises of the bounds can be met

The worlds have toy primitives, and the wins come by luck on the oracles. Met stands at 5 of 7, at all caps that allow
one call of each kind, and at no other row. -/
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Shared.Games Common
/-- For each win, one adversary meets the hypotheses of Counted and of Quantum and wins with a chance above 0. -/
def MetBy {G : Setting} (T : Signer G) : Prop := 1 ≤ G.W.qG ∧ 1 ≤ G.W.qS ∧ ∃ (C' : PieceSet G) (ld : Party G), Fit C' ld ∧ ∀ c,
  ∃ (A : Foe T) (h N : ℕ), A.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧
    Sends Call.isOra A.shadow N ∧ 0 < (game T c).chance A.shadow
/-- Some choice is allowed, and MetBy holds at each of the sizes, under any caps that allow each call of repair. -/
def Met : Prop := ∀ M : Caps, 1 ≤ M.devices → 1 ≤ M.keys → 1 ≤ M.messages → 1 ≤ M.perKey → 1 ≤ M.restores → (∃ x : Choice, x.Ok) ∧
  ∀ z ∈ Live.sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧ @MetBy M _ (Masked.signer ρ W)
end Rime.Estimates.Repair.Bound
