import Rime.Estimates.Repair.Statement.Forgery
import Rime.Estimates.Repair.Statement.Numbers
/-! # Keys from seeds and repair: the classical bound in closed form, in the forgery game

The closed form for the inner game holds for the forgery game on both hashes, at twice the moves. It is classical, and
identity keys enter by the game whose forger names the signer's randomness. -/
open Rime.Estimates.Repair.Reductions
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Closed
open Rime.Estimates.Bound (Fit)
open Rime.Model.Closed (eps)
variable {ρ : Row} {W : World ρ.n}
/-- The adversary of the inner game, in the world that counts the runs of the party h. -/
def inner {w : Encoding.Wire (setting ρ W)} (h : Fin ρ.n) (A : Player (both (code w))) : Reductions.Inner ρ (counting W h) :=
  direct (inBoth (moved h A))
/-- The bound for at most q hash calls and N moves. In the first part qG bounds the runs of some honest party, and the
right side is a sum over the honest parties. In the second it bounds the runs of the party h of the world. -/
def ClosedForm : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld (k : Counts), letI := k.caps
  Fit C' ld → Capped W → k.Under W → ∀ c q N w (A : Player (both (code w))) ε, Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → eps (Closed.size ρ q (2 * N)) ≤ ε →
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Closed.Covers (W := counting W h) C' ld c (inner h A) ε (a h)) →
      chance _ k True c A ≤ ∑ h ∈ univ \ W.C, side ρ W c ε (a h)) ∧
    ∀ a, Closed.Covers C' ld c (direct (inBoth A)) ε a → chance _ k False c A ≤ side ρ W c ε a
end Rime.Estimates.Repair.Model
