import MoulinHelped.Model.Bytes.Approvals
import MoulinHelped.Model.Tight
/-! # Logged starts, names and origins on disks, and stored shares

These claims read the layer of `Model/Bytes/Approvals`, which they do not change. The last claim reads no layer. A session of a key
generation or resharing is told apart by the number that the game gives it, which the shares that it stores carry. Runs that do
not commit are not counted. `Statement/Given` counts sessions against the approvals that operators gave.

An old party approves a resharing only with a valid key file. The wire starts a new party only on a name that an honest
party stored, a test that no real party can make, and it refuses a committee that lists an honest host's encapsulation key
for a corrupt party. A withdrawal ends no online phase, and the mark on a share, erasure and order numbers are not
modelled. The wire also refuses a resharing from or to a committee outside the game, and the layer one between
descriptions that differ in their last 64 bytes. This is the form without the sealed layer. Under that layer one session
can store under several names. Among the old parties one honest approval can suffice, and a resharing can start from at
most f honest holders.

The bounds are not part of the combined claim. By hand, at its caps and 2^70 messages, those of `Given`, `Counted`,
`Named`, `OneKey` and `StoredOnBytes` are 2^59 times the advantage against ML-KEM plus 2^-115 (2^59 times the cap on
failures) at 2^128 classical calls, or 2^-92 at 2^128 quantum and classical calls in depth 2^32. The clause for quantum
adversaries is void from 2^126 calls at full depth, from about 2^167 calls of both kinds at any depth, and from 2^220
quantum calls alone at depth 2^32. The term for ML-KEM can lie far above these floors. `Descends` adds the bound on
forgery by MLWE and SelfTargetMSIS, with its own floor. The last step of each ML-KEM solver decides the event, by a test
of names, a matching or an interpolation whose work no claim counts. -/
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (d : Hosts G) (s : State G)

/-- The disk of some party that stored a share with the public part key holds a report under this name. -/
def NameOf (name : Bytes) (key : KeyInfo) : Prop := ∃ e ∈ d.disk, e.2.name = name ∧ ∃ v, (e.1, key, v) ∈ s.stored
/-- The honest parties of a key generation or resharing. A batch has none here. -/
def keying : Task G → Finset (Party G)
  | .keygen ρ => G.members ρ \ G.corrupt | .reshare S _ ρ => (S ∪ G.members ρ) \ G.corrupt | _ => ∅
/-- The logged approval g is for the task: toward its committee and, in a resharing, in the role of party j and under a name of
the share that the run reads. Its host is not read here. -/
def Serves (j : Party G) (g : Grant G) : Task G → Prop
  | .keygen ρ => g.r.name = [] ∧ (ρ, g.new) ∈ d.committees
  | .reshare S key ρ => NameOf d s g.r.name key ∧ (g.joins ↔ j ∉ S) ∧ (ρ, g.new) ∈ d.committees ∧
      (key.committee, g.r.committee) ∈ d.committees ∧ g.r.rho = key.rho ∧ g.r.t = key.t
  | _ => False
/-- The session of a run: its task and its number. -/
def session (a : OnlineRun G) : Task G × ℕ := (a.transcript.task, a.own.1)
/-- Each session that passed its commit point has, at each of its honest parties, an entry of its own in the log that the
layer writes at each start, and the entries of one session have one name. An entry names no session. -/
def OwnApprovals : Prop := ∃ (entry : Task G × ℕ → Party G → ℕ) (name : Task G × ℕ → Bytes), ∀ a ∈ s.runs, let x := session a
  ∀ j ∈ keying x.1, (∃ g, d.spent.reverse[entry x j]? = some (j, g) ∧ g.r.name = name x ∧ Serves d s j g x.1) ∧
    ∀ b ∈ s.runs, let y := session b; j ∈ keying y.1 → entry y j = entry x j → y = x

/-- The run a stored the share with the public part key, and the report e of its party has that committee and key. After a key
generation the report has no origin. After a resharing its origin is the name of the share that the run read. -/
def WroteOn (a : OnlineRun G) (e : Party G × Report) (key : KeyInfo) : Prop := a ∈ s.runs ∧ a.party = e.1 ∧ (∃ v, (e.1, key, v) ∈ s.stored) ∧
  key.runNo = a.own.1 ∧ e.2.Reads ∧ (key.committee, e.2.committee) ∈ d.committees ∧ e.2.rho = key.rho ∧ e.2.t = key.t ∧
  match a.transcript.task with
  | .keygen _ => e.2.origin = []
  | .reshare _ old _ => NameOf d s e.2.origin old ∧ key.keyNo = old.keyNo
  | _ => False
/-- The disks hold one report for each stored share, which the run that stored it wrote. Two reports have one name exactly when
their shares have one public part, so come from one session. -/
def TrueNames : Prop := (s.stored.map (·.1)).Nodup ∧ d.disk.map (·.1) = s.stored.map (·.1) ∧ (∀ e ∈ d.disk, ∃ a key, WroteOn d s a e key) ∧
  ∀ e ∈ d.disk, ∀ e' ∈ d.disk, ∀ y ∈ s.stored, ∀ y' ∈ s.stored, y.1 = e.1 → y'.1 = e'.1 → (e.2.name = e'.2.name ↔ y.2.1 = y'.2.1)

/-- Each committed session has a logged start of its own at each honest party. The log does not show what operators gave. -/
def Counted : Prop := ∀ (G : Setup) (k : Kit G), k.Ok →
  Rare k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => ¬ OwnApprovals o.2.2 s) fun _ _ _ => 0
/-- A name on a disk stands for one sharing, and an origin for the sharing that the resharing read. -/
def Named : Prop := ∀ (G : Setup) (k : Kit G), k.Ok →
  Rare k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => ¬ TrueNames o.2.2 s) fun _ _ _ => 0
/-- A certified report f that names the report r of an honest party's share as its origin, and has its key, stands on the disk of
a party that stored its share in a resharing of that very sharing. The resharing need not have ended at the other parties.
This joins the claim on certificates with the one above. -/
def Descends : Prop := Bounded (fun _ (o : ℕ × Report × File) => do
    let ok := (← certified o.2.2) ∧ o.2.2.1.origin = o.2.1.name ∧ (← o.2.2.1.keyHash) = (← o.2.1.keyHash)
    pure (decide ok, .forged o.1 (← holding o.2.2.1) o.2.2.2)) fun _ =>
  event fun ((no, r, f, _), (ok, _), d) s => ok ∧ ∃ y ∈ s.stored[no]?, (y.1, r) ∈ d.disk ∧
    ¬ ∃ a key S ρ, (a.party, f) ∈ d.disk ∧ WroteOn d s a (a.party, f) key ∧ a.transcript.task = .reshare S y.2.1 ρ
/-- All stored shares of a key, reported or not, have one public key, and the shares of one session have one public part. -/
def OneKey : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → Rare k (fun _ : Unit => pure (true, .shareModQ 0 0))
  (event fun _ s => ∃ y ∈ s.stored, ∃ y' ∈ s.stored, y.2.1.keyNo = y'.2.1.keyNo ∧ ¬ (y.2.1.rho = y'.2.1.rho ∧ y.2.1.t = y'.2.1.t) ∨
    y.2.1.runNo = y'.2.1.runNo ∧ y.2.1 ≠ y'.2.1) fun _ _ _ => 0
/-- Controls: the event on names occurs if two sharings have one name, if a sharing has two names, or if no run of a party has
the number of its stored share. -/
def NamesFire : Prop := ∀ (G : Setup) (d : Hosts G) (s : State G), ∀ e ∈ d.disk, ∀ y ∈ s.stored, y.1 = e.1 →
  (∀ e' ∈ d.disk, ∀ y' ∈ s.stored, y'.1 = e'.1 → (e.2.name = e'.2.name ↔ y.2.1 ≠ y'.2.1) → ¬ TrueNames d s) ∧
  ((∀ a ∈ s.runs, a.party = e.1 → a.own.1 ≠ y.2.1.runNo) → ¬ TrueNames d s)
/-- What the first event counts: an honest party is in no more committed key generations and resharings than the log has
entries for it. -/
def Counts : Prop := ∀ (G : Setup) (d : Hosts G) (s : State G) (j : Party G), OwnApprovals d s →
  #((s.runs.map session).toFinset.filter (j ∈ keying ·.1)) ≤ #{i ∈ range d.spent.length | d.spent.reverse[i]?.map (·.1) = some j}
/-- On bytes, the stored shares of a key, reported or not, lie on polynomials of degree f through one value with true
tags, one polynomial for each session and public key. This binds nothing where a session has at most f shares. A valid key
needs a report. -/
def StoredOnBytes : Prop := ∀ (G : Setup) (k : Kit G), k.Ok →
  Against fun v M A => Close (k := k) (fun (_ : Unit) s => pure (decide (Tight.Apart s))) v M A (G.maxRuns / 2 ^ 329)
end MoulinHelped.Approvals.Exact
