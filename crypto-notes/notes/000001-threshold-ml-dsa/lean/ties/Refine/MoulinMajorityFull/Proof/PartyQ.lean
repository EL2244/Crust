import Refine.MoulinMajorityFull.Proof.LocalRuns
import Refine.MoulinMajorityFull.Proof.PartyAdmit
import Refine.MoulinMajorityFull.Proof.PartyCalls
import Refine.MoulinMajorityFull.Proof.PartyWords
/-! # A Signer's process on plain data, as a program of the game on code

partyQ does on plain data what Signer does. Its start stands for Signer::new, gives the process the number 0, and
refuses where Committee::from_bytes refuses or the count has more than 64 bits. Each call takes its Box into the host
and then makes the model's call, and it fails once the process has taken 2^39 calls. -/
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

/-- What the model reads beside its state, at each table: the operations on a ready batch (ops), the code of a run (run)
and the test on the size of a deal (rd). readyIs ties a ready batch to the game's ended batch, and batchView to its
attempts; the model's calls read neither. -/
structure QParts (B W : Type) where
  (ops : Tables → ReadyOps B W) (run : Tables → RunQ (DutyQ B W) B) (rd : Tables → AdmitReads)
  (readyIs : ∀ {G : Setup}, Tables → B → Here G → OutputShares → Duty G → ReadyBatch → Prop)
  (batchView : ∀ {G : Setup}, Tables → B → Here G → ReadyBatch → Prop)

namespace SignerQ
variable {B W : Type}

def fresh (X : Tables) (host : Host) (roster : Bytes) : SignerQ B W where
  party := ⟨host, roster, 0, fun _ => false, fun _ => none, {}, fun _ => none, fun _ => none, 0⟩
  number := 0
  committeeHash := X.hashOf "cohort" [roster]
  title := Approvals.titleOf roster
  keyGens := 0
  messages _ := none

def first (X : Tables) (seed hedge roster : Bytes) (count : ℕ) (box : Box) : Result (Option (SignerQ B W)) :=
  if ¬ count < 2 ^ 64 then .ok none
  else if ¬ roster.length ≤ Aeneas.Std.Usize.max then .fail .panic
  else if ¬ Words.committeeTakes X roster then .ok none
  else if seed.length = 64 ∧ hedge.length = 64 then
    .ok (some (fresh X ⟨fun i => seed.getD i.val 0, hedge, count, box.tape, if box.fault.fails then 0 else 3, true,
      box.disk, box.faults⟩ roster))
  else .fail .panic

def call (p : QParts B W) (X : Tables) (x : Public) (box : Box) (s : SignerQ B W) : Result (Shown × SignerQ B W) :=
  if ¬ s.calls < 2 ^ 39 then .fail .panic else
  let s := { s with party := { s.party with host := s.party.host.enter box }, calls := s.calls + 1 }
  match x with
  | .start d => s.startOn (p.run X) (p.rd X) X d false
  | .join d => s.startOn (p.run X) (p.rd X) X d true
  | .openSigning h o => s.openOnline X (p.ops X) (p.run X) h o
  | .step h c pr f => s.step (p.run X) h c pr f
  | .disclose h => s.showRun (p.run X) h
  | .abort h => pure (s.endRun h)
  | w => Words.word X s w
end SignerQ

def partyQ {G : Setup} {B W : Type} (p : QParts B W) : Program G where
  σ _ := SignerQ B W
  start g seed hedge roster c box := SignerQ.first g seed hedge roster c box
  call g x box s := s.call p g x box
  disk _ s := s.party.host.files
end Refine.MoulinMajorityFull
