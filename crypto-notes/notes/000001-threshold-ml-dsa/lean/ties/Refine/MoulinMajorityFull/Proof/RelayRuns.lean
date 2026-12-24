import Refine.MoulinMajorityFull.Proof.RelayWords
/-! # The relay's starts of runs and signing sessions

*Runs.* A start or a join goes below, after the hedge and the count that the call names, if the mirror of the process
admits it. The source has not failed, the task reads, the process has a party for it, an approval is left, and the
disk is known to hold no share where a key generation or a join will store one (St.Free). The deal of a batch stays
within the cap of batch::carried, and the parts of a packed task fit (PackFits). The rest of Test::TaskForm is the
game's own test of the task. A message from below means that the run started and spent its approval, and none means
that the task was refused and the process is as before.

The code spends the approval once the task passes, also if the first step then fails, and the layer of approvals
spends it only if the run starts. The two agree, since outside a stop that step does not fail: no start runs under a
source that fails, each committee on which the process started or that an approval names has valid host keys
(Proof.PartyTakesAll), and World.Caps keeps the game below its cap on ciphertexts.

*Signing sessions.* On a ready batch, the relay first reads the hash at "approval" of the name of the batch's share
and the message. Signer::open_signing reads it only if the run identifier matches, so elsewhere the read only adds a
point. If the identifier matches and the message is approved, the opening goes below, where the layer logs it and the
game tests the attempts. If they fail, the code fails Test::FreshAttempts, and the batch stays, as in the game. A
message with no approval starts nothing, and the batch stays too. -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- Sets the process of host h. -/
def St.put (s : St G) (h : Party G) (p : Proc G) : St G := { s with procs := update s.procs h (some p) }
/-- A message as it shows. An empty one counts as none. -/
def leaving (m : Bytes) : Option Bytes := if m = [] then none else some m
/-- The party at which a process runs a task. A key generation must name the process's own committee and runs at the party
of the host key, and a join runs at that party of the new committee. A batch and the old side of a resharing run at
the party of the host's stored share. -/
def St.partyFor (s : St G) (h : Party G) (p : Proc G) (new : Bool) (x : TaskOf) : Option (Party G) :=
  let at' (y : Bytes) := (s.committeeBy y).bind fun (ρ, d) => (partyOf d (s.pk h)).bind (partyAt ρ)
  if x.kind = 1 ∧ ¬ new then (s.committeeBy x.committee).bind fun (_, d) => if d = p.committee then at' x.committee else none
  else if (x.kind = 2 ∨ x.kind = 3 ∨ x.kind = 4) ∧ ¬ new then
    (s.stored.find? fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h).map (·.party)
  else if x.kind = 3 ∧ new then at' x.new else none
/-- An approval is left for the task. A batch needs none. -/
def Proc.Approves (p : Proc G) (new : Bool) (x : TaskOf) : Prop :=
  if x.kind = 1 then 0 < p.keygens else if x.kind = 2 ∨ x.kind = 4 then True
  else if new then 0 < (p.joining.lookup (x.keyShare, x.new)).elim 0 (·.1) else 0 < (p.resharing.lookup (x.keyShare, x.new)).getD 0
/-- Host h holds a share on the committee with the hash y. -/
def St.Has (s : St G) (h : Party G) (y : Bytes) : Prop := ∃ e ∈ s.stored, e.committee = y ∧ e.host = h
/-- The code's test at admission: the disk is known to hold no share where a key generation or a join will store one. -/
def St.Free (s : St G) (h : Party G) (f : Fault) (new : Bool) (x : TaskOf) : Prop :=
  if x.kind = 1 then ¬ f.taken ∧ ¬ s.Has h x.committee else if new then ¬ f.taken ∧ ¬ s.Has h x.new else True
/-- The approvals once the run has taken one. -/
def Proc.spend (p : Proc G) (new : Bool) (x : TaskOf) : Proc G :=
  if x.kind = 1 then { p with keygens := p.keygens - 1 } else if x.kind = 2 ∨ x.kind = 4 then p
  else if new then
    let j := (p.joining.lookup (x.keyShare, x.new)).elim p.joining fun e => assoc p.joining (x.keyShare, x.new) (e.1 - 1, e.2)
    { p with joining := j }
  else { p with resharing := assoc p.resharing (x.keyShare, x.new) ((p.resharing.lookup (x.keyShare, x.new)).getD 0 - 1) }
/-- The key whose share a new party will store: ρ and t of the report in its approval to join. It is 0 for other runs. -/
def Proc.keyFor (p : Proc G) (new : Bool) (x : TaskOf) : Shared.Gauss.Key × Vec 6 Fq :=
  if new then (p.joining.lookup (x.keyShare, x.new)).elim (0, 0) fun e => (e.2.2.rho, e.2.2.t) else (0, 0)
/-- A start that shows no handle and no message. -/
def no : Shown := .started none none
/-- The cap of batch::carried on a plain batch: the two entries that the first party deals hold at most 2^24 bytes in all. -/
def Carried' (t : MoulinMajority.Task G) : Prop := ∀ i ∈ t.partyList.head?,
  (Field.targets t i (.deal false)).length * Form.size (dealForm t false) +
    (Field.targets t i (.deal true)).length * Form.size (dealForm t true) ≤ 2 ^ 24
/-- The same cap on a packed batch: the last party's entry in the deal holds at most 2^24 bytes. -/
def CarriedPacked (t : MoulinMajority.Task G) : Prop := ∀ i ∈ t.partyList.getLast?, Form.size ((packing t i 2 {}).map (·.1)) ≤ 2 ^ 24
/-- The counts of slots and of signers of a packed batch, the two bytes of part 6 of its task, counted from 0. -/
def sizeOf (q : List Bytes) : ℕ × ℕ := ((q.getD 6 []).getD 0 0 |>.val, (q.getD 6 []).getD 1 0 |>.val)
/-- The count of slots is not 0, and the task lists parties of its committee in rising order, so that the first w of them
are the signers. The game's test of a task asks this too, and a start that the code admits passes it. So the relay
refuses only what the code refuses. -/
def PackFits (rs : List (ℕ × Bytes × Bytes)) (q : List Bytes) : Prop :=
  (sizeOf q).1 ≠ 0 ∧ ∃ x ∈ rs, x.2.2 = q.getD 3 [] ∧ (q.getD 4 []).tail =
    ((((G.members x.1).filter fun i => (q.getD 4 []).tail.contains (.ofNat 256 (G.point i))).sort (· ≤ ·)).map
      fun i => (.ofNat 256 (G.point i) : Fin 256))
/-- The task of a plain or packed batch as the game reads it, on the relay's committees. Of the key it keeps only the
committee. -/
def St.batchTask (s : St G) (d : Bytes) : Option (MoulinMajority.Task G) := (decodeParts d).bind fun q =>
  (s.committeeBy (q.getD 3 [])).map fun (ρ, _) =>
    .batch ((G.members ρ).filter fun i => (q.getD 4 []).tail.contains (.ofNat 256 (G.point i))) ⟨0, 0, ρ, 0, 0⟩
      (if q.getD 1 [] = [4] then ⟨((q.getD 2 []).headD 0).val, (sizeOf q).1, (sizeOf q).2⟩ else ((q.getD 2 []).headD 0).val)

/-- A start of the task d at host h, or a join if new is set, with the fault f and the count c of the source. The game's
count is set to the count of the code's first read. A run that starts takes the next number of the process and the
next link, and shows its handle and first message. -/
def St.start (s : St G) (h : Party G) (p : Proc G) (f : Fault) (c : ℕ) (new : Bool) (d : Bytes) : Dn G (Shown × St G) :=
  match readTask d, if p.dead then none else (readTask d).bind (s.partyFor h p new) with
  | some x, some j => if (p.Approves new x ∧ s.Free h f new x) ∧ (x.kind = 2 → ∃ t ∈ s.batchTask d, Carried' t) ∧
      (x.kind = 4 → ∃ t ∈ s.batchTask d, CarriedPacked t) ∧ (x.kind = 4 → PackFits (G := G) s.committees ((decodeParts d).getD [])) then do
      let _ ← real (.hedge p.hedge (upTo (if x.kind = 2 ∨ x.kind = 4 then 2 else 0) c))
      let y ← real (.start j d)
      match y with
      | some m =>
        let n := p.started + 1
        let r : RunOf G := {
          c := s.links, party := j, kind := if new then 4 else if x.kind = 4 then 2 else x.kind, owner := n,
          parts := (decodeParts d).getD [],
          committee := x.committee, new := x.new, rho := (p.keyFor new x).1, t := (p.keyFor new x).2,
          origin := if new then x.keyShare else [],
          slots := if x.kind = 4 then (sizeOf ((decodeParts d).getD [])).1 else 0,
          w := if x.kind = 4 then (sizeOf ((decodeParts d).getD [])).2 else 0 }
        pure (.started (some (p.number, n)) (leaving m),
          { s.put h { p.spend new x with runs := (n, r) :: p.runs, started := n } with links := s.links + 1 })
      | none => pure (no, s)
    else pure (no, s)
  | _, _ => pure (no, s)

/-- A signing session on the ready batch b with the opening o, whose three parts are the run identifier, the attempts and
the message. -/
def St.sign (s : St G) (h : Party G) (p : Proc G) (c : ℕ) (b : Handle) (o : Bytes) : Dn G (Shown × St G) :=
  match (if p.dead ∨ b.1 ≠ p.number then none else p.ready.lookup b.2), decodeParts o with
  | some rd, some [sid, ts, m] => (approvalRead (G := G) rd.named m) >>= fun _ =>
    if rd.sid = sid ∧ (rd.named, m) ∈ p.approved then do
      let _ ← real (.hedge p.hedge c)
      let y ← real (.sign rd.c o)
      match y with
      | some msg =>
        let n := p.started + 1
        let r : RunOf G := {
          c := s.links, party := rd.party, kind := 5, owner := b.2, parts := rd.parts, msg := m, attempts := ts.length - 1,
          named := rd.named, slots := rd.slots, w := rd.w, passed := rd.passed }
        pure (.started (some (p.number, n)) (leaving msg),
          { s.put h { p with runs := (n, r) :: p.runs, started := n } with links := s.links + 1 })
      | none => pure (no, s)
    else pure (no, s)
  | _, _ => pure (no, s)
end Refine.MoulinMajorityFull
