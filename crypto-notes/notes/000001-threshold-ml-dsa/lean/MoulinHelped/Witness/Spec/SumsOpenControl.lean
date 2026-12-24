import MoulinHelped.Model.SumsOpen
/-! A control: in a game whose pads run over all signers, from streams that the adversary does not see, a pad is left in
the sum. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.SumsOpen
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Correct
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The game's step that forms a padded message, with pads over all signers in place of the honest ones. -/
def paddedAll (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : X (Vals × State G) := let d := a.transcript
  if f.holds (s.last a) then do
    let v ← (s.fast.pads.lookup d).elim
      ((fun π j => padOver j d.task.signers (fun i => (π j i, π i j)) .online) <$> sample (unif (Table G))) pure
    pure (State.formed { s with fast.pads := (d, v) :: s.fast.pads } a f ((f.body (additiveShares d.task a.party a.own.2)).sum + v a.party + x))
  else pure (0, s)
/-- Some moves of the game with these pads lead from u to u' at the table g. -/
def TraceAll (g : Tables) : GameState G × List (Note G) → GameState G × List (Note G) → Prop := Relation.ReflTransGen fun u u' => ∃ x r,
  (r, u'.1) ∈ (fixed g (host (mode { realHooks with pad := paddedAll } fun _ _ _ => pure 0) x u.1)).support ∧ u'.2 = notes u.1.2 u'.1.2 x r ++ u.2
/-- That game reaches a state in which a pad is left. -/
def Control : Prop := ∃ (G : Setup) (g : Tables) (u : GameState G × List (Note G)), G.Ok ∧ TraceAll g (GameState.init, []) u ∧ PadLeft u.2
end MoulinHelped.SumsOpen
