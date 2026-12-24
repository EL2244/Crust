import Refine.SeedEngineFirm.Statement.Mirror
import Refine.SeedEngineFirm.Statement.Tally
/-! # Records and messages

What an account reads of a run beside its plan (section 4 of specs/exact-robust.md): its digests, the replies to Open and the messages of the prover. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.firm.account.record (Record Sent)

/-- The digests from g_0 on, and the bytes of the replies to all places of Open so far. -/
structure Log where
  views : List Bytes
  opened : Bytes
def logIn (r : Record) : Log := ⟨r.views.val.map (bytes ·.val), bytes r.opened.val⟩
def Log.done (y : Log) : ℕ := y.views.length - 1
def Log.bytes (y : Log) : Bytes := le 2 y.views.length ++ le 2 y.opened.length ++ y.views.flatten ++ y.opened
/-- A record from the start of some bytes, and the bytes that it took. -/
def logOf (b : Bytes) : Option (Log × ℕ) :=
  let count := number (b.take 2); let len := number ((b.drop 2).take 2); let end' := 4 + 64 * count + len
  if 0 < count ∧ count ≤ 2 ^ 10 ∧ end' ≤ b.length then
    some (⟨(List.range count).map fun i => (b.drop (4 + 64 * i)).take 64, (b.drop (4 + 64 * count)).take len⟩, end') else none
/-- The places of Open whose replies are in after round r, with their checks. -/
def opensBy (P : Plan) (r : ℕ) : List (ℕ × ℕ) := (tallies P).zipIdx.flatMap fun c => c.1.tests.val.flatMap fun t =>
  ((t.lasts.val.map (·.place.val)).filter fun p => (step P p).round.val ≤ r).map (c.2, ·)
/-- The record up to round r, from the digests and the replies u. -/
def logAt (P : Plan) (views : List Bytes) (u : ℕ → Vec) (r : ℕ) : Option Log :=
  let opened := (opensBy P r).flatMap fun a => (step P a.2).public.elim [] fun p => encode 2 (step P a.2).ring (u p.val)
  if r < views.length ∧ opened.length < 2 ^ 16 then some ⟨views.take (r + 1), opened⟩ else none
/-- The replies to the places of Open of check c. -/
def Log.replies (y : Log) (P : Plan) (c : ℕ) : Option (List Vec) :=
  let all := opensBy P y.done; let rings := all.map fun a => (step P a.2).ring
  if y.opened.length = eachBytes rings then (eachOf rings y.opened).map fun l => ((all.zip l).filter (·.1.1 = c)).map (·.2) else none
/-- Each place of Open exists and opens one whole value. -/
def OpensOk (P : Plan) : Prop := (tallies P).length < cap ∧ ∀ c ∈ tallies P, c.tests.val.length ≤ 4 ∧ ∀ t ∈ c.tests.val, t.lasts.val.length ≤ 32 ∧
  ∀ a ∈ t.lasts.val, a.place.val < P.steps.val.length ∧ let s := step P a.place.val
    CheckRing s.ring ∧ s.ring ≠ .Six ∧ ∀ u ∈ s.public, IsShown P u.val s.ring 1
/-- The source s gives the messages msg, and an account may read them if closed is set. -/
def Tells {S : Type} (inst : Sent S) (s : S) (closed : Bool) (msg : ℕ → ℕ → Bytes) : Prop :=
  inst.closed s = .ok closed ∧ ∀ r j : Usize, inst.message s r j ⦃ b => bytes b.val = msg r.val j.val ⦄
/-- The shadow on the replies u, and the record up to round r. -/
def Shades (P : Plan) (views : List Bytes) (u : ℕ → Vec) (r : ℕ) (x : core.result.Result (firm.mirror.Mirror × Record) Abort) : Prop :=
  Matches (fun a y => (IsMirror a.1 (.onReplies P u) ∧ a.1.provers.val = 0 ∧ a.1.words.val = []) ∧ logIn a.2 = y) x (orElse .Order (logAt P views u r))

/-- **Records.** decode returns on all bytes. -/
def Records : Prop := Words64 → (∀ P, FirmOk P → OpensOk P) ∧
  (∀ r : Record, r.views.val ≠ [] → firm.account.record.Record.done r ⦃ n => n.val = (logIn r).done ⦄) ∧
  (∀ r : Record, r.views.val.length < cap → r.opened.val.length < 2 ^ 48 → firm.account.record.Record.encode r ⦃ b => bytes b.val = (logIn r).bytes ⦄) ∧
  (∀ b : Slice U8, firm.account.record.Record.decode b ⦃ r =>
    Matches (fun a y => (logIn a.1, a.2.val) = y) r (orElse .Malformed (logOf (bytes b.val))) ⦄) ∧
  ∀ P u (done : Usize), OpensOk P →
    let Is (views : alloc.vec.Vec (Array U8 64#usize)) (r : core.result.Result Record Abort) :=
      Matches (logIn · = ·) r (orElse .Order (logAt P (views.val.map (bytes ·.val)) u done.val))
    (∀ (r : run.Run) s, r.plan = P → r.firm = some s → Shows P r.store.publics.val u → firm.account.record.Record.of_run r done ⦃ Is s.views ⦄) ∧
    ∀ c : relay.Relay, c.plan = P → Shows P c.publics.val u → firm.account.record.Record.of_relay c done ⦃ Is c.desk.views ⦄

/-- **The three sources.** A run tells its own messages, which an account may read once the run is closed, a relay those of all preparers, and Unread none. -/
def Sources : Prop := Words64 →
  (Tells firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent () true (fun _ _ => []) ∧
    ∀ r, firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.shadow () r = .ok (.Err .Order)) ∧
  (∀ (r : run.Run) s, r.firm = some s → let inst := run.Run.Insts.Seed_engineFirmAccountRecordSent
    Tells inst r (decide (r.stage ≠ .Stopped ∧ s.phase = .Closed)) (fun a _ => (Rust.owned s.sent.val).getD a []) ∧ ∀ u (done : Usize), Mirrored r.plan →
      OpensOk r.plan → Shows r.plan r.store.publics.val u → inst.shadow r done ⦃ Shades r.plan (s.views.val.map (bytes ·.val)) u done.val ⦄) ∧
  ∀ c : relay.Relay, let inst := relay.Relay.Insts.Seed_engineFirmAccountRecordSent
    Tells inst c true (fun a j => if j ∈ members (preparers c.plan) then
      ((c.desk.log.val.map (Rust.owned ·.val)).getD a []).getD (members (preparers c.plan % 2 ^ j)).card [] else []) ∧ ∀ u (done : Usize), Mirrored c.plan →
      OpensOk c.plan → Shows c.plan c.publics.val u → inst.shadow c done ⦃ Shades c.plan (c.desk.views.val.map (bytes ·.val)) u done.val ⦄

end Refine.SeedEngineFirm
