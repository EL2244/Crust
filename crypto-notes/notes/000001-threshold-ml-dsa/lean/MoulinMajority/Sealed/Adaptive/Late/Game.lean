import MoulinMajority.Adaptive.Model.Game
/-! # The game over ideal channels with falls and late names

This is the game of `Adaptive/Model/Game` with one more power of the adversary, that of `LateNames/Model/Game`. In a key generation or a
resharing it may name once more, with the reply to round 2, the streams that a standing party shares with the parties that have fallen by
then. By then it has seen the deal of this party, and all that the falls have shown. The party reads the new streams from then on. For a fallen
party of the session a new name is a shift of the old streams, since the adversary named these or saw them at the fall. The deal is linear in the streams, so the game adds
the known difference to the deal in its log, which is then the deal on the new streams and no record of what was sent. The tests on a reply, an
abort and the log of tags read entries and steps alone. A later fall of the party shows the new streams.

The game holds no copies. It shows one deal for each run, and a reduction from the sealed layer must form the deals of other copies and show
that one copy alone goes on. All that is ideal or left out in `Adaptive/Model/Game` is so here. -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

section
variable [Bad] (ρ : Task G → Plan)
namespace Late
/-- Streams for some parties. -/
abbrev Names (G : Setup) := Party G → Option (PairStreams × PairStreams)
/-- A new name for a corrupt party takes the place of the old one. -/
def renamed (old new : Names G) (j : Party G) : Option (PairStreams × PairStreams) := if j ∈ G.corrupt then (new j).or (old j) else old j
/-- The deal of party i on the named streams, with 0 for all others. -/
def dealOn (t : Task G) (i : Party G) (x : Names G) (b : Bool) : Party G → Vals := (ρ t).entry t i ⟨fun j => (x j).getD 0, 0, 0⟩ b
end Late
open Late
/-- A key generation or resharing that waits for the reply to round 2 takes new names. -/
def PrepRun.rename (a : PrepRun G) (x : Names G) : PrepRun G :=
  let t := a.transcript.task; let old := a.own.1.named; let new := renamed old x
  if a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ t matches .batch .. then { a with
    own := ({ a.own.1 with named := new }, a.own.2)
    log := a.log.modifyHead fun y => (y.1, { y.2 with deal := fun b j => y.2.deal b j + (dealOn ρ t a.party new b j - dealOn ρ t a.party old b j) }) }
  else a
/-- The state in which a move is answered. -/
def World.late (w : World G) : Move G → World G
  | .reply c _ p => { w with runs := w.runs.modify c (·.rename ρ p.named) }
  | _ => w
end
/-- The same at the parties that have fallen so far. A fall names nothing. -/
def Stand.late (z : Stand G) : Act G → Stand G
  | .move x => letI := Bad.of z.fallen; { z with w := z.w.late Task.plan x }
  | .fall _ => z
/-- The game's answers. -/
def Stand.answerLate (x : Act G) (z : Stand G) : X (x.Reply × Stand G) := Stand.answer x (z.late x)
/-- The game, whose verdict is the step last on the adversary's output and the final state. -/
def gameFallsLate (last : α → Stand G → X Bool) : Game Unit (Act.Reply (G := G)) α :=
  .on Ora.law (pure ((), Stand.init)) Stand.answerLate last
/-- If the move answers round 2 of a key generation or a resharing, its names for fallen parties are those that the run holds. -/
def Act.Early (z : Stand G) : Act G → Prop
  | .move (.reply c _ p) => letI := Bad.of z.fallen; ∀ a ∈ z.w.runs[c]?, a.transcript.past.length = 1 → ¬ a.transcript.task matches .batch .. →
      Late.renamed a.own.1.named p.named = a.own.1.named
  | _ => True
end MoulinMajority.Adaptive
