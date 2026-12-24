import Aggregate.Inner.Statement.WalkGame
/-! # Inner proofs without a message list in the walk game

This module defines a variant of the walk game in which no inner proof carries a pointer to a message list, so every
run names the empty message list. All other parts of the game are those of the walk game that a `WalkGame.Reading`
builds. The module states the conditions `Ok` that each inner proof must meet, with the check and the `Doomed`
condition taken at the empty message list. It also states that the variant meets the `Rules` of a game under these
conditions, provided that `0 ≤ N.κ` and `Uniform G c.stream N` hold. The game belongs to the security analysis of the
inner proof, whose round errors stand in section 11 of specs/aggregate-inner-proof.md. -/

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.OneMessageWalk

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame

variable {T : Sorts} {U Y S : Type} (c : WalkGame.Reading T U Y S) (κ : ℚ)

/-- The game `c.game κ G` with `msgPtrs` set to the function that returns the empty list. No inner proof of this game
points to a message list, and every other field is unchanged. -/
noncomputable def game (G : Game T) : Game T := { c.game κ G with msgPtrs := fun _ => [] }

/-- `Ok c G N` holds when the following clauses hold at every statement `st` with `c.admits st`. Trees 0 and 1 of `c.trees
st` exist and have `round` 0, `c.rounds st` is at most `N.R`, the values `places t.capLog t.steps` over all trees `t`
sum to at most `N.n0`, and `entries (c.trees st) r` is at most `N.β` for every `r`. No tree uses `G.msgLab` as its
leaf label or node label, and `G.code` is injective on message lists of length at most `c.room st`. At the empty
message list, the protocol `c.q st []` is `Fair`, its `iop` is `Ordered` with argument 2 and `Timed` for the trees
with argument 0, and `c.found st c₀ c₁ []` implies `c.holds st c₀ []` for all `c₀` and `c₁`. For every `ws` such that
`c.derived st (ws 0)` holds and `c.found st (ws 0) (ws 1) []` fails, the tree of that `iop` on `ws` is `Doomed` for
`c.good st` with error `N.κ`. -/
def Ok [Fintype Y] [Nonempty Y] (G : Game T) (N : Nums) : Prop :=
  ∀ st, c.admits st →
    (∀ j < 2, ∃ t ∈ (c.trees st)[j]?, t.round = 0) ∧ c.rounds st ≤ N.R ∧
    ((c.trees st).map fun t => places t.capLog t.steps).sum ≤ N.n0 ∧
    (∀ r, entries (c.trees st) r ≤ N.β) ∧
    (∀ t ∈ c.trees st, t.leafLab ≠ G.msgLab ∧ t.nodeLab ≠ G.msgLab) ∧
    (∀ ρ ρ', ρ.length ≤ c.room st → ρ'.length ≤ c.room st → G.code ρ = G.code ρ' → ρ = ρ') ∧
    (c.q st []).Fair ∧ (c.q st []).iop.Ordered 2 ∧ Timed (c.trees st) (c.q st []).iop 0 ∧
    (∀ c₀ c₁, c.found st c₀ c₁ [] → c.holds st c₀ []) ∧
    ∀ ws, c.derived st (ws 0) → ¬ c.found st (ws 0) (ws 1) [] →
      Doomed (ENNReal.ofReal N.κ) (c.good st) ((c.q st []).iop.tree ws)

/-- The claim covers every reading `c`, game `G` and numbers `N`, where `T.Val` is finite and `Y` is finite and non-empty.
It assumes that `N.κ` is at least 0, that `Uniform G c.stream N` holds, and that `Ok c G N` holds. It concludes that
`game c N.κ G`, the game with no pointer to a message list, meets `Rules` for `N`. -/
def WideRulesStmt : Prop :=
  ∀ (T : Sorts) (U Y S : Type) [Fintype T.Val] [Fintype Y] [Nonempty Y]
    (c : WalkGame.Reading T U Y S) (G : Game T) (N : Nums), 0 ≤ N.κ → Uniform G c.stream N →
    Ok c G N → Rules (game c N.κ G) N

end Aggregate.Iop.OneMessageWalk
