import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.StreamKept
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Model.Bytes.Approvals
import MoulinMajority.Proof.Packed.Base
/-! # The relay's state

The relay keeps a mirror of each host's process, formed from public bytes, the moves with their faults and counts, and
the replies from below. It holds no secret. The run identifier of task.rs is called sid, as in the game.

The kind of a run is 1 for a key generation, 2 for a batch, 3 for a resharing at an old party, 4 for a resharing at a
new party, and 5 for a signing session. A packed batch, whose task has kind 4, is a run of kind 2 with slots ≠ 0. Past
its commit point it goes on as a plain batch among its signers. Rounds count from 1 as the game counts them. Past the
commit point of a packed batch the code's count is one higher, and RunOf.wire gives it. -/
open Shared.Gauss MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup}

/-- A run or a signing session as the relay sees it. -/
structure RunOf (G : Setup) where
  /-- The number of its link below. -/
  (c : ℕ)
  /-- The party that runs it. -/
  (party : Party G)
  /-- The kind, from 1 to 5. -/
  (kind : ℕ)
  /-- The round that the next reply must close, in the game's count. -/
  (round : ℕ := 1)
  /-- The number of its batch for a signing session, and else its own number. -/
  (owner : ℕ)
  /-- The parts of its task. A signing session has those of its batch. -/
  (parts : List Bytes)
  /-- committee is the hash of the task's committee, and is empty in a signing session. new is the hash of the new
  committee in a resharing, and else empty. -/
  (committee new : Bytes := [])
  /-- sid is the run identifier, from the first reply on, and transcript is the hash of the transcript so far. A signing
  session keeps neither. -/
  (sid transcript : Bytes := [])
  /-- The seed ρ of the key whose share the run stores, and 0 until it is known. -/
  (rho : Key := 0)
  /-- The vector t of the key whose share the run stores, and 0 until it is known. -/
  (t : Vec 6 Fq := 0)
  /-- At a new party, the name of the old stored share, and else empty. -/
  (origin : Bytes := [])
  /-- The message M' of a signing session. -/
  (msg : Bytes := [])
  /-- attempts counts the attempts of a signing session, and live those that have a challenge. -/
  (attempts live : ℕ := 0)
  /-- The name of the share that the run has stored, or in a signing session the name of its batch's share. -/
  (named : Bytes := [])
  /-- slots and w count the slots and the signers of a packed batch, also in its signing sessions, and are else 0. -/
  (slots w : ℕ := 0)
  /-- Set once a signer of a packed batch is past the commit point, and in the signing sessions of that batch. -/
  (passed : Bool := false)
/-- The round that the next reply must close, in the code's count. The code counts each reply, while the game returns to
the count of a plain batch at the commit point of a packed one. So a signer's batch counts one more from there on. -/
def RunOf.wire (r : RunOf G) : ℕ := if r.kind = 2 ∧ r.passed then r.round + 1 else r.round
theorem RunOf.wire_of_not (r : RunOf G) (h : ¬ (r.kind = 2 ∧ r.passed = true)) : r.wire = r.round := if_neg h
/-- A batch that takes signing sessions. -/
structure ReadyOf (G : Setup) where
  /-- The number of the batch's link below. -/
  (c : ℕ)
  /-- sid is the run identifier, which an opening must name, and named is the name of the stored share under which the
  batch ran. -/
  (sid named : Bytes)
  /-- The party that holds the batch. -/
  (party : Party G)
  /-- The parts of the batch's task. -/
  (parts : List Bytes)
  /-- slots and w count the slots and the signers of a packed batch, and are else 0. -/
  (slots w : ℕ := 0)
  /-- Whether the run passed the commit point of a packed batch. Its signing sessions then read the task among the signers. -/
  (passed : Bool := false)
/-- The mirror of a host's process: what its start named, its counts, its approvals, its runs and its ready batches. -/
structure Proc (G : Setup) where
  /-- The number of the Signer, which its handles carry. -/
  (number : ℕ)
  /-- committee holds the bytes of the committee on which the process started, and hedge the hedge of the source that the
  attacker named then. -/
  (committee hedge : Bytes)
  /-- The count of the source that the start named. No answer reads it, since each call names its own. -/
  (count : ℕ)
  /-- The count of calls that reached the process. -/
  (calls : ℕ := 0)
  /-- Set once the source has failed. -/
  (dead : Bool := false)
  /-- The approvals of key generation that are left. -/
  (keygens : ℕ := 0)
  /-- The approved messages, each with the name of its stored share. -/
  (approved : List (Bytes × Bytes) := [])
  /-- The resharings left at an old party, by the name of the stored share and the hash of the new committee. -/
  (resharing : List ((Bytes × Bytes) × ℕ) := [])
  /-- The resharings left at a new party, by the same pair, with the old committee's hash and the key's report. -/
  (joining : List ((Bytes × Bytes) × ℕ × Bytes × Approvals.Report) := [])
  /-- The runs and signing sessions that the relay keeps, by their numbers. -/
  (runs : List (ℕ × RunOf G) := [])
  /-- The ready batches, by the numbers of their runs. -/
  (ready : List (ℕ × ReadyOf G) := [])
  /-- The count of runs and signing sessions started, which is the number of the last. -/
  (started : ℕ := 0)
/-- The public part of a share that a party stored. -/
structure KeptShare (G : Setup) where
  /-- The party that stored it. -/
  (party : Party G)
  /-- committee is the hash of its committee, under which it lies on the disk, and called is its name. -/
  (committee called : Bytes)
  /-- The host whose disk holds it. -/
  (host : Party G)
  /-- The seed ρ of the key. -/
  (rho : Key)
  /-- The vector t of the key. -/
  (t : Vec 6 Fq)
  /-- The hash of the key, as tasks name it. -/
  (key : Bytes)
/-- The relay's state. -/
structure St (G : Setup) where
  /-- The public host keys. -/
  (pk : Party G → Bytes)
  /-- The committees that the game took, each with its number, bytes and hash. -/
  (committees : List (ℕ × Bytes × Bytes) := [])
  /-- The process of each host, if one has started. -/
  (procs : Party G → Option (Proc G) := fun _ => none)
  /-- The count of processes started. -/
  (made : ℕ := 0)
  /-- The count of links below, which is the number that the next run or signing session takes. -/
  (links : ℕ := 0)
  /-- The stored shares, newest first, in the order of the game's list. -/
  (stored : List (KeptShare G) := [])
  /-- The starts and joins of a key generation or a resharing that passed the tests. -/
  (keygen : ℕ := 0)
  /-- The starts of a key generation that passed the tests at the host that leads the run. -/
  (keysLed : ℕ := 0)
  /-- The starts of a resharing that passed the tests at the host that leads the run. -/
  (resharingsLed : ℕ := 0)

/-- The number and the bytes of a committee with the hash y, if the relay holds one. -/
def St.committeeBy (s : St G) (y : Bytes) : Option (ℕ × Bytes) := (s.committees.find? (·.2.2 = y)).map fun x => (x.1, x.2.1)
/-- Sets the value at a key of a list of pairs. -/
def assoc {κ ν : Type} (l : List (κ × ν)) (k : κ) (v : ν) : List (κ × ν) := (k, v) :: l.filter (·.1 ≠ k)
/-- Removes a key from a list of pairs. -/
def drop' {κ ν : Type} (l : List (κ × ν)) (k : κ) : List (κ × ν) := l.filter (·.1 ≠ k)
/-- Drops the run of number o, each signing session that it owns, and the ready batch of that number, as
Participant::drop_steps does. -/
def Proc.dropOwner (p : Proc G) (o : ℕ) : Proc G :=
  { p with runs := p.runs.filter (fun x => x.1 ≠ o ∧ x.2.owner ≠ o), ready := drop' p.ready o }
/-- Withdraws the marked messages under each name. Their approvals go, and so do the signing sessions on them. -/
def Proc.takeBack (p : Proc G) (marks : Bytes → Prop) : Proc G :=
  { p with approved := p.approved.filter (fun x => ¬ marks x.2), runs := p.runs.filter fun x => ¬ (x.2.kind = 5 ∧ marks x.2.msg) }
/-- A link with no keys, for party j in the task t after n replies. It serves to parse a reply as the game does. -/
def probe (t : MoulinMajority.Task G) (j : Party G) (n attempts live : ℕ) : Link G :=
  { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := attempts, live := live }
/-- The reply parses, and the shares that it lists for each value lie on one polynomial of degree at most f at the task's
parties. This is Test::OpenedDegree on public bytes. -/
def Fits' (t : MoulinMajority.Task G) (j : Party G) (n attempts live : ℕ) (common private' : Bytes) : Prop :=
  let l := probe t j n attempts live
  ∃ x ∈ l.cut common private', (fit G.point t.parties t.f (l.common x { pk := fun _ => [] } 0 common).list).isSome
