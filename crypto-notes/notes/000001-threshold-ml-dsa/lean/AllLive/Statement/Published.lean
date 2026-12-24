import AllLive.Statement
import Common.Ladder.Statement.Pruned
/-! # The all-live signer: the published form of SelfTargetMSIS

`advTarget` is an advantage against the form of SelfTargetMSIS with the standard's two calls of the hash (`World.stmsis65`).
`Common.Ladder` turns a solver of that form into one of the published form, which has one oracle onto uniform challenges
(`Ladder.stmsisPublished`), up to `Ladder.oracleLoss`. Its theorem counts the calls on every branch of a draw (`Prog.Calls`),
while `Cheap` counts them on the branches that can occur (`Law.Calls`). A solver with its impossible branches cut off
(`prune`) has the same distribution, and so the same advantage, and meets the count that the ladder asks. -/
noncomputable section
namespace AllLive
open Classical Common Finset

/-- The solver of the published form: the ladder's solver around the pruned solver of `advTarget`. -/
def toPublished {G : Setting} (S : Finset G.Party) (A : Adversary G) :=
  Ladder.toOne fun a t => prune ((Inner.toTarget G.C G.qs S).run ((outer G).run A) (a, t))

/-- **The published form.** For an adversary with `q` calls of oracles and `M` requests, the term `advTarget` is at most
the advantage of the named solver against the published SelfTargetMSIS of ML-DSA-65, plus the ladder's loss at the count
of calls that `Cheap` gives. It serves classical calls, and the two calls that the ladder's solver adds are not stated. -/
def Published : Prop := ∀ (G : Setting) (S : Finset G.Party) (A : Adversary G) (q M : ℕ), Counted A q M → #G.C < G.r.N →
  let n := q + G.r.work * (M + 2) + 9 * 2701 * (G.qs * G.r.K)
  advTarget S A ≤ Ladder.stmsisPublished (toPublished S A) + Ladder.oracleLoss n
end AllLive
