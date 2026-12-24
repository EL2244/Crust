import MoulinHelped.Probed.Model.Game
/-! # Helped Moulin over ideal channels, with tests of a verdict and late names

This is the game of `Probed/Model/Game` with one more power of the adversary. In a key generation or a resharing it may name the streams
that a party shares with corrupt parties once more, with the reply to round 2. By then it has seen the deal of this party and all
that other parties have sent. The party reads the new streams from then on, also for its pads after the commit point. The deal is linear
in the streams, so the game adds the known difference to the deal in its log, which is then the deal on the new streams and no record
of what was sent. The tests on a reply, an abort and the log of tags read entries and steps alone.

The game holds no copies. It shows one deal for each run. The reduction from the sealed layer in `Sealed/Keys` forms the deals of other
copies and shows that one copy alone goes on (after reply 6 of a resharing several may, with one inner history), for forgery, for keys and shares, and for the consistency of stored shares, with no report. All that is ideal or left out in `Model/Game` and `Probed/Model/Game` is so here. -/
noncomputable section
namespace MoulinHelped
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α : Type} {m : Type → Type u} [Monad m] (ρ : Task G → Plan)

/-- Streams for some parties. -/
abbrev Names (G : Setup) := Party G → Option (PairStreams × PairStreams)
/-- A new name for a corrupt party takes the place of the old one. -/
def renamed (old new : Names G) (j : Party G) : Option (PairStreams × PairStreams) := if j ∈ G.corrupt then (new j).or (old j) else old j
/-- The deal of party i on the named streams, with 0 for all others. -/
def dealOn (t : Task G) (i : Party G) (x : Names G) (b : Bool) : Party G → Vals := (ρ t).entry t i ⟨fun j => (x j).getD 0, 0, 0⟩ b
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
/-- The game's answers. -/
def answerLate (μ : Mode G m) (x : Move G) (w : World G) : m (x.Reply × World G) := answer ρ μ x (w.late ρ x)
/-- The answer to a move, on both states. -/
def hostLate {m : Type → Type 1} [Monad m] (μ : Mode G (StateT (State G) m)) (x : Move G) (z : GameState G) : m (x.Reply × GameState G) :=
  host μ x (z.1.late Task.plan x, z.2)
/-- The game, whose verdict is the step last on the adversary's output and the final state. -/
def gameLate (last : α → State G → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init)) (hostLate (modeProbed realHooks fun _ _ _ => pure 0)) fun a z => last a z.2
/-- If the move answers round 2 of a key generation or a resharing, its names for corrupt parties are those that the run holds. -/
def Move.Early (w : World G) : Move G → Prop
  | .reply c _ p => ∀ a ∈ w.runs[c]?, a.transcript.past.length = 1 → ¬ a.transcript.task matches .batch .. → renamed a.own.1.named p.named = a.own.1.named
  | _ => True
end MoulinHelped
