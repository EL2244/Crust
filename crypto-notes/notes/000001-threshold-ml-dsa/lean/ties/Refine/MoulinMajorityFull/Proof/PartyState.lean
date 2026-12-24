import Refine.MoulinMajorityFull.Proof.PartyModel
/-! # The state of a Signer on plain data

Committees, tasks and stored shares are kept as the bytes from which the code read them. A ready batch B and a signing
session W are values that the model reads through ReadyOps alone. -/
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games

/-- What a new party holds for a resharing: the bytes of the old committee, of the new committee and of the key. -/
structure JoinQ where (old new key : Bytes)
/-- The approvals of resharing, by the name of the stored share and the hash of the new committee, each with the runs
left. old holds the new committee's bytes at an old party, and new what a new party joins with. -/
structure ApprovalsQ where
  (old : Dig × Dig → Option (Bytes × ℕ) := fun _ => none) (new : Dig × Dig → Option (JoinQ × ℕ) := fun _ => none)
/-- What a run starts from, as Duty of participant/runs.rs holds it. A key generation, batch, resharing or join has its
task and the party's place, with the committee, the stored share and its name, the new committee, or the approval to
join. A signing session has its ready batch, the attempts and message of its opening, and the session that these
attempts gave. -/
inductive DutyQ (B W : Type)
  | key (task : Bytes) (place : ℕ) (roster : Bytes)
  | batch (task : Bytes) (place : ℕ) (named : Dig) (record : Bytes)
  | reshare (task : Bytes) (place : ℕ) (named : Dig) (record : Bytes) (new : Bytes)
  | join (task : Bytes) (place : ℕ) (joining : JoinQ)
  | online (ready : B) (tries message : Bytes) (wave : W)
/-- What a signing session reads of a ready batch: its run identifier (sid), the name of its stored share (keyShare), and
the count of attempts left. take stands for Attempts::take: it gives the session and the batch after it, or an end,
and none where the code does not return. -/
structure ReadyOps (B W : Type) where
  (sid : B → Bytes) (keyShare : B → Dig) (left : B → ℕ) (take : B → Bool → Bytes → Bytes → Option (Except EndQ (W × B)))
/-- A Signer's process. It holds the party's state, the Signer's number, the hash and title of its committee, its count of
approved key generations, and its approved messages by the approval's hash, each with the name of the stored share and
what a certificate signs. The code keeps no count like calls, which the model reads only to fail where no play goes. -/
structure SignerQ (B W : Type) where
  (party : PartyQ (DutyQ B W) B ApprovalsQ) (number : ℕ) (committeeHash : Dig) (title : Bytes) (keyGens : ℕ)
  (messages : Dig → Option (Dig × Option Bytes)) (calls : ℕ := 0)
end Refine.MoulinMajorityFull
