import Common.Hops.Proof.LawVia
import Shared.Games.Base.Mean
import MoulinHelped.Witness.Runs.Pass
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem fixed_call (z : Ora) : fixed g (call z : X z.Ans) = PMF.pure (g z) := rfl

theorem late_next (s : State G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : OnlineRun G) (hc : s.runs[c]? = some a)
    {q : PostCommit G (Option ReadyBatch)} (hq : a.take s.tags (fun _ => False) r p = some (.inr q)) :
    fixed g (State.answer realHooks (.next c r p) s) = fixed g (State.settle realHooks c q
      { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }) := by
  simp only [State.answer, hc, hq]
  rfl

theorem late_fly (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (f : Outgoing G OutputShares)
    (k : Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G (Option ReadyBatch)) :
    fixed g (State.settle realHooks c (.send f k) s) = PMF.pure (.sent (f.body a.own.2),
      { s with runs := s.runs.set c (a.send f (f.body a.own.2) k s.tags).1, tags := (a.send f (f.body a.own.2) k s.tags).2 }) := by
  simp only [State.settle, hc, Option.elim, realHooks]
  simp only [pure_bind, hc, Option.getD_some]
  rfl

theorem late_ask (s : State G) (c : ℕ) (a : OnlineRun G) (hc : s.runs[c]? = some a) (x : Ask) (k : x.Ans → PostCommit G (Option ReadyBatch)) :
    fixed g (State.settle realHooks c (.ask x k) s) =
      (fixed g (s.serve a x)).bind fun y => fixed g (State.settle realHooks c (k y.1) y.2) := by
  simp only [State.settle, hc, Option.elim, realHooks, id]
  rw [Hop.fixed_bind]
end MoulinHelped.Witness
