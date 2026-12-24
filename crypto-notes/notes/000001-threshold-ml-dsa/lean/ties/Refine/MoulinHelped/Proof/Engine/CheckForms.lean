import Refine.MoulinHelped.Proof.Engine.Shows
open MoulinHelped
/-! # The form of the claims on the check -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
variable {G : Setup} (X : Tables)

abbrev CheckRest (G : Setup) := Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G Unit
/-- The session stands at step j of the check, counted from 0: the rounds from here on are those of the check. -/
structure InCheck (H : Here G) (j : ℕ) : Prop where
  (attempts : H.l.attempts = 0) (start : H.l.start = 0) (past : 3 + j ≤ H.l.n) (few : H.l.n < 31)
  (rounds : ∀ k < 7, H.l.task.rounds.getD (H.l.n - j + k) [] = (checkRounds H.l.task).getD k [])
/-- The message m is that of the step s in H, and At holds with the rest k. -/
def CheckSends (role : Role) (At : engine.Engine → Here G → ℕ → CheckRest G → Prop) (H : Here G) (j : ℕ) (s : Outgoing G (PartyState G)) (k : CheckRest G)
    (e : engine.Engine) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
  s.step = .other ∧ s.spread = false ∧ MessageIs X role (H.sent' s) (s.body H.own) m ∧ Flies role (H.sent' s) ∧
    (role = .live → (H.sent' s).ReadsBack X) ∧ At e (H.sent' s) j k
/-- At e H j k says that the engine e waits in H for the reply to step j, from 1, and that the check goes on as k. -/
structure Checks (role : Role) (At : engine.Engine → Here G → ℕ → CheckRest G → Prop) : Prop where
  start : ∀ {ch e} {H : Here G} {seen a}, ChannelIs role true 0 ch H → (role ≠ .follower → H.Named X) → (role = .live → H.Keyed) →
    Plan.Small H.l.task.plan H.l.task → InCheck H 0 → EngineAt role e H.l.task H.l.party H.own seen a [] 0 [] false →
    (seen.map (·.1.1.length)).sum ≤ H.l.task.plan.products →
    engine.Engine.check_start e ch ⦃ m => ∃ s k, H.l.task.plan.check H.l.task H.l.party seen (H.l.n + 1) = .send s k ∧ CheckSends X role At H 1 s k e m ⦄
  step : ∀ {ch e} {H : Here G} {k d x common o} (j : Usize), At e H j.val k → LandedIs role H.l d x common →
    ChannelIs role true 0 ch (H.afterAt X o x common) →
    engine.Engine.check (X := X.ext) e ch d j ⦃ r => match k (H.landingAt X x common).r (H.landingAt X x common).lst with
      | .fail => r.1 = .Err (faultOf (H.afterAt X o x common).why)
      | .done _ => j.val = 6 ∧ r.1 = .Ok none
      | .send s k' => j.val < 6 ∧ ∃ m, r.1 = .Ok (some m) ∧ CheckSends X role At (H.afterAt X o x common) (j.val + 1) s k' r.2 m ⦄
end Refine.Helped
