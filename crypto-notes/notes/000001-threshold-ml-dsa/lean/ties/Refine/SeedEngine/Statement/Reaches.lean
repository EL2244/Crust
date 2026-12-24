import Refine.SeedEngine.Statement.Apart
import Refine.SeedEngine.Statement.Relay
/-! # Honest messages reach the code, and the tests refuse other replies

The claims on honest steps speak of prepared states, which no public call leaves behind. The first three claims join them to the calls
of the code, the second and third for plans on fields, as Sending says. The last two read no code. They say which replies pass the tests of Join and Verdict, and not who can compute them. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- **send begins with prepare.** It gives the same message, refusal and state as send on the state that prepare gives. -/
def SendPrepared : Prop := ∀ aes k (x z : Party), x.On k → x.prepare = .ok (.ok (), z) → x.send aes k = z.send aes k

/-- **The code sends the honest messages.** Let the state s of the code hold x j, and let z j be what prepare gives on x j. If the
targets send m from z, then send on s returns m j and holds the next state. -/
def SendReaches : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k r g (x z x' : ℕ → Party) m, RunOk P →
  Sending aes P k r g z x' m → ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) → ∀ s, Runs s (x j) →
    run.Run.send s (k j) ⦃ o s' => Matches Same o (.ok (m j)) ∧ Runs s' (x' j) ⦄

/-- **The end of an honest batch passes in the code.** Take the premises of HonestBatch, with Apart in the place of the premise on
blinds, and let the code hold the states x of the targets and c of the coordinator before Verdict. Then send gives the messages m, round
answers them, and finish gives the digest. On fields the premise on ties asks nothing for m = 1. -/
def CodePasses : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k (T : Table) x c (z x' : ℕ → Party) m,
  RunOk P → FlowOk P → Placed P → Panels P → Dealing P → Apart P → T.Wired P → Going aes P k T x c →
  (∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem ∧ T.Covers j ((z j).withBlinds aes (k j)).mem) →
  Sending aes P k (rounds P + 1) c.g z x' m → ClaimsHold P T.mem →
  (P.link.isSome → ∃ y, HoldAll P z y ∧ (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ ∀ m ≤ 1, TiesHold P y T.mem m) →
  ∃ reply : ℕ → Bytes,
    (∀ d, Coordinates P d c → ∀ M : Slice (alloc.vec.Vec U8), owned M.val = (allTargets P).map m →
      relay.Relay.round d M ⦃ e _ => Matches (fun a b => owned a.val = b) e (.ok ((allTargets P).map reply)) ⦄) ∧
    ∀ j ∈ allTargets P, ∀ s, Runs s (x j) → run.Run.send s (k j) ⦃ o s' => Matches Same o (.ok (m j)) ∧
      ∀ b : Slice U8, bytes b.val = reply j → run.Run.finish s' b ⦃ o' _ => Matches (fun a d => bytes a.val = d) o' (.ok c.g) ⦄ ⦄

/-- **Join refuses each reply other than the kept one**, with Test if it has 32 bytes, and the target stops. -/
def JoinRefuses : Prop := ∀ aes k (x : Party) reply, x.On k → x.stage = .Joined → reply ≠ x.kept →
  x.take aes k reply = .ok (.error (if reply.length = 32 then .Test else .Malformed), x.stop)

/-- **finish passes on minus the kept value alone.** It refuses each other reply, with Test if the reply is well formed, and the
target stops. -/
def FinishRefuses : Prop := ∀ (x : Party) reply, Plain x.plan → x.stage = .Verdict → x.kept.length = eachBytes (checkRings x.plan) →
  let minus := negated (checkRings x.plan)
  if minus x.kept = some reply then (x.finish reply).1 = .ok x.g
  else x.finish reply = (.error (if reply.length = x.kept.length ∧ (minus reply).isSome then .Test else .Malformed), x.stop)

end Refine.SeedEngine.Batch
