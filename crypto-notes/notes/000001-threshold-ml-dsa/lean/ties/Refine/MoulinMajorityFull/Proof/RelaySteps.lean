import Refine.MoulinMajorityFull.Proof.RelayRuns
/-! # The relay's answers to a reply, a disclosure and an end

A step goes below as a reply on the run's link, after the hedge and the count that the call names. The relay reads
what the code does from the answer and from public bytes, and mirrors it. A disclosure goes below as an abort, and an
end stays with the relay.

*The answer none.* The reply failed Test::OwnEntry or Test::Encoding, or the link is closed, or a ciphertext failed
the game's test, which Kit.Takes makes a test of its length. The code drops the run, and with a signing session its
batch.

*One byte.* This is the game's mark of a failed tag (Link.put). The code shows a complaint in a batch or a signing
session, and nothing in a key generation or resharing. No message after a reply has one byte (Proof.JoinPlanCalm).

*An empty message.* The party has no field in this round, or a test of the steps failed, or the run ends with nothing
to send. The relay reads the case from the round, where the round shows it.
- At reply 3 or 5 of a signing session whose lists fit (Fits'), no attempt has a challenge or none was accepted
(Next::Missed), and the session alone is dropped. Each other empty message of a session is a failure, which drops the
batch.
- At reply 19 a batch is ready if its lists fit, and else it fails.
- At the reply that stores a share, the store stands only on a message, since that message carries tags. The next
reply meets only the tests of its own entry, its encoding and its tags, so an empty message there is the report. It
shows only if the disk confirms the write of the mark.
- At reply 23 of a key generation the code reads its source only once the step has passed. So only a message there,
under a source that fails, marks the source as failed and drops all runs of the process.
- A key generation, resharing or batch that fails elsewhere stays in the mirror. Its link below is closed, so each
later reply or disclosure comes back as none. The relay then shows nothing, as the code does for a run that it has
dropped.

*Packed batches.* A helper ends at reply 17. A signer's run is marked as passed at reply 18, also on an empty message,
which leaves its link closed. It goes on as a plain batch among the signers, in the game's count of rounds. St.step
tests the code's count (RunOf.wire), in which the batch is ready at reply 20.

*Stores.* The relay drops the run and sends nothing below if the disk says that the name is taken or does not write,
or if the host holds a share on that committee (Test::FreeName). So its list holds the shares on the code's disks. It
forms the hash of the share's key by calls below, for the test of a join. The hashes of transcripts follow
Approvals.respond. Those of a signing session are not formed, since nothing reads them. -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- A key generation draws its wide masks from the source after the reply that closes this round. -/
def wideAt : ℕ := 23
/-- The round whose reply stores the share: 27 in a key generation, and 6 at a new party of a resharing. The next reply
gives the report. -/
def storesAt (kind : ℕ) : ℕ := if kind = 1 then 27 else 6
/-- A batch takes signing sessions after the reply that closes this round, in the game's count. -/
def readyAt : ℕ := 19
/-- An old party of a resharing sends its last message after the reply that closes this round. -/
def resharedAt : ℕ := 5
/-- A signer of a packed batch passes the commit point at the reply that closes this round. Its next reply closes this
round again in the game's count. A helper ends one reply earlier, with the echo of the commit point as its last
message. -/
def packedPassAt : ℕ := 18

/-- Forms the run identifier at the first reply and the hash of the transcript at each reply, by calls below, as
Approvals.respond does. -/
def RunOf.digest (r : RunOf G) (common : Bytes) : Dn G (RunOf G) := do
  let sid ← if r.round = 1 then hashing "rid" (r.parts ++ pieces (.replicate (common.length / 64) 64) common) else pure r.sid
  let dg ← hashing "view" [if r.round = 1 then sid else r.transcript, common]
  pure { r with sid := sid, transcript := dg }
/-- In a key generation, reads ρ from the shares that reply 25 lists, and t from those of reply 27. -/
def RunOf.keyed (r : RunOf G) (common private' : Bytes) : RunOf G :=
  let τ : Trace G := {
    party := r.party, parts := [], r := ⟨[], [], 0, 0, []⟩, new := [], makes := true, joins := true, n := r.round - 1 }
  let x := τ.fitted common private'
  let w := G.f (G.committee r.party) + 1
  if r.kind = 1 ∧ r.round = 25 then { r with rho := rhoOf fun l => (x 0 l).1 }
  else if r.kind = 1 ∧ r.round = 27 then { r with t := Moulin.Proof.reduced fun c => (x (c % w) (c / w)).1 } else r
/-- The hash of the committee on which the run stores its share: the task's own in a key generation, and else the new one. -/
def RunOf.storedUnder (r : RunOf G) : Bytes := if r.kind = 1 then r.committee else r.new
/-- The report of the share that the run stored. -/
def RunOf.report (r : RunOf G) : Report := ⟨r.storedUnder, r.named, r.rho, r.t, r.origin⟩
/-- The task of a batch as the wire reads it, to parse replies and to find the signers. Past the commit point of a packed
batch it is the task among the signers (Task.afterCommit). Of the key only the committee is read, so its other parts
are 0. -/
def RunOf.task (s : St G) (r : RunOf G) : Option (MoulinMajority.Task G) := (s.committeeBy (r.parts.getD 3 [])).map fun (ρ, _) =>
  let t : MoulinMajority.Task G := .batch ((G.members ρ).filter fun i => (r.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i))) ⟨0, 0, ρ, 0, 0⟩
    (if r.slots = 0 then ((r.parts.getD 2 []).headD 0).val else ⟨((r.parts.getD 2 []).headD 0).val, r.slots, r.w⟩)
  if r.passed then t.afterCommit else t
/-- The count of attempts that have a challenge, read from the length of the party's message in round 4 of a signing
session. That message holds one value mod P for each such attempt and a tag of 32 bytes for each other party. -/
def liveOf (t : MoulinMajority.Task G) (j : Party G) (m : Bytes) : ℕ :=
  ((List.range 33).find? fun n => Form.size [(false, n)] + 32 * (t.partyList.erase j).length = m.length).getD 0

/-- What the code shows and keeps after the answer from below, for run number n at host h. r is the run's public state
after the reply, and key the hash of its key. If the disk writes a share and does not confirm it, the share joins the
list, the run is dropped, and nothing shows. A report shows only if the disk confirms its mark. -/
def St.after (s : St G) (h : Party G) (p : Proc G) (f : Fault) (n : ℕ) (r : RunOf G) (key common private' : Bytes) :
    Option Bytes → Shown × St G
  | none => (.sent none, s.put h (p.dropOwner r.owner))
  | some m =>
    let fail := (Shown.sent none, s.put h (p.dropOwner r.owner))
    let fits (k : ℕ) (attempts live : ℕ) := ∃ t ∈ r.task s, Fits' t r.party k attempts live common private'
    if m.length = 1 then (if r.kind = 2 ∨ r.kind = 5 then (.sent (some m), s.put h (p.dropOwner r.owner)) else fail)
    else if r.kind = 5 ∧ m = [] then
      if (r.round = 3 ∨ r.round = 5) ∧ fits (r.round - 1) r.attempts r.live then (.sent none, s.put h { p with runs := drop' p.runs n })
      else fail
    else if r.kind = 1 ∧ r.round = wideAt ∧ m ≠ [] ∧ f.fails then
      (.sent none, s.put h { p with dead := true, runs := [], ready := [] })
    else if (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind then
      if m = [] then fail else
      let s' := { s with stored := ⟨r.party, r.storedUnder, r.transcript, h, r.rho, r.t, key⟩ :: s.stored }
      if f.confirms then (.sent (leaving m), s'.put h { p with runs := assoc p.runs n { r with round := r.round + 1, named := r.transcript } })
      else (.sent none, s'.put h (p.dropOwner r.owner))
    else if (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind + 1 then
      (if f.confirms then .report r.report.write else .sent none, s.put h (p.dropOwner r.owner))
    else if r.kind = 2 ∧ r.round = readyAt then
      if m = [] ∧ fits (readyAt - 1) 0 0 then
        (.sent none, s.put h { p with runs := drop' p.runs n, ready := (n, ⟨r.c, r.sid, r.parts.getD 5 [], r.party, r.parts, r.slots, r.w, r.passed⟩) :: p.ready })
      else fail
    else if r.kind = 3 ∧ r.round = resharedAt then (.sent (leaving m), s.put h (p.dropOwner r.owner))
    else if r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt ∧ ∃ t ∈ r.task s, r.party ∈ t.signers then
      (.sent (leaving m), s.put h { p with runs := assoc p.runs n { r with round := packedPassAt, passed := true } })
    else if r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round + 1 = packedPassAt ∧ ¬ ∃ t ∈ r.task s, r.party ∈ t.signers then
      (.sent (leaving m), s.put h (p.dropOwner r.owner))
    else if r.kind = 5 ∧ r.round = 5 then (.sent (leaving m), s.put h { p with runs := drop' p.runs n })
    else
      let r' := if r.kind = 5 ∧ r.round = 3 then { r with live := ((r.task s).map fun t => liveOf t r.party m).getD 0 } else r
      (.sent (leaving m), s.put h { p with runs := assoc p.runs n { r' with round := r.round + 1 } })

/-- A reply to the run with the handle b, which closes round φ. It shows nothing and changes nothing if the source has
failed, the run is unknown or φ is not the round that the code awaits. The game's count is set to the count at which
the code would read for the wide masks. -/
def St.step (s : St G) (h : Party G) (p : Proc G) (f : Fault) (c : ℕ) (b : Handle) (common private' : Bytes) (φ : ℕ) :
    Dn G (Shown × St G) :=
  match if p.dead ∨ b.1 ≠ p.number then none else p.runs.lookup b.2 with
  | none => pure (.sent none, s)
  | some r =>
    if r.wire ≠ φ then pure (.sent none, s)
    else if (r.kind = 1 ∨ r.kind = 4) ∧ φ = storesAt r.kind ∧ (f.taken ∨ ¬ f.writes ∨ s.Has h r.storedUnder) then
      pure (.sent none, s.put h (p.dropOwner r.owner))
    else do
      let _ ← real (.hedge p.hedge (upTo 3 c))
      let y ← real (.reply r.c common private')
      let r' ← if r.kind = 5 then pure r else (·.keyed common private') <$> r.digest common
      let key ← if (r.kind = 1 ∨ r.kind = 4) ∧ φ = storesAt r.kind then keyHashing r'.rho r'.t else pure []
      pure (s.after h p f b.2 r' key common private' y)

/-- The coordinator's End on a run, which goes below as an abort and shows the disclosure, if any. The run is dropped, and
with a signing session its batch. -/
def St.disclose (s : St G) (h : Party G) (p : Proc G) (b : Handle) : Dn G (Shown × St G) :=
  match if p.dead ∨ b.1 ≠ p.number then none else p.runs.lookup b.2 with
  | none => pure (.sent none, s)
  | some r => (fun y => (.sent (y.bind leaving), s.put h (p.dropOwner r.owner))) <$> real (.abort r.c)

/-- The host ends a run. The run, its signing sessions and its ready batch are dropped, and nothing goes below. -/
def St.finish (s : St G) (h : Party G) (p : Proc G) (b : Handle) : Shown × St G :=
  (.sent none, if b.1 = p.number then s.put h (p.dropOwner b.2) else s)
end Refine.MoulinMajorityFull
