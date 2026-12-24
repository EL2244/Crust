import Refine.MoulinMajorityFull.Proof.CoordinatorIs
import Refine.MoulinMajorityFull.Proof.FipsPure
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.OnlineIs
open Common Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Shared.Games Moulin.Proof moulin_majority_full
open Moulin.Engine (nth)

def CoordinatorAttempts {G : Setup} (ts : signing.Attempts) (D : RunState G) (p : ReadyBatch) : Prop :=
  AttemptsIs ts p (G.params D.l.task.committee) none (fun τ => nth (D.zs τ)) ∧ ts.attempts.val.length ≤ 32 ∧ 17 ≤ D.l.n ∧ D.due = none ∧
    D.l.task.partyList.head? = some D.l.party ∧ D.l.task.slots = 0 ∧ D.l.live ≤ 32 ∧ D.l.taken ≤ 32

def CoordinatorJob (X : Tables) {G : Setup} (start : Array (Array U8 64#usize) 2#usize) : coordinator.Job → Job G → Prop
  | .Batch task roster key fresh, .batch D => ∃ S, ∃ K : Size, ∃ i,
      D = { l := { bareLink (.batch S D.key K) 0 i with parts := (asked task).parts }, key := D.key,
            nu := D.nu, dr := D.dr } ∧
      (Task.batch S D.key K : MoulinMajority.Task G).partyList.head? = some i ∧ task.kind = kindOf (Task.batch S D.key K : MoulinMajority.Task G) ∧
      task.attempts.val = K.attempts ∧
      Rust.nats task.parties.val = (Task.batch S D.key K : MoulinMajority.Task G).partyList.map G.point ∧ Laid G D.key.committee (bytes roster.val) ∧
      PublicKeyIs key D.key.rho (X.ora (.a D.key.rho)) D.key.t ∧
      bytes fresh.val[0]!.val = D.nu ∧ bytes fresh.val[1]!.val = D.dr ∧ G.params D.key.committee = .c32
  | .Signing w, .session D p ts m =>
      bytes start.val[0]!.val = D.l.sid ∧ bytes start.val[1]!.val = D.l.digest ∧ D.l.attempts = ts.length ∧ ts ≠ [] ∧
      D.l.start = D.l.n ∧ 17 ≤ D.l.n ∧ D.past = [] ∧ D.due = none ∧ D.l.task.partyList.head? = some D.l.party ∧
      OnlineIs w p (G.params D.l.task.committee) none (fun τ => nth (D.zs τ)) ts (Fips.muOf X.H ⟨p.key.rho, p.A, high p.key.t⟩ m) ∧
      ts.Nodup ∧ (∀ τ ∈ ts, τ < 32) ∧ D.l.live ≤ 32 ∧ D.l.taken ≤ 32 ∧ D.kept = false ∧ ts.Pairwise (· < ·) ∧
      D.l.task.slots = 0
  | _, _ => False

def coordinatorRels (X : Tables) : Rels := ⟨fun ts D p => CoordinatorAttempts ts D p, fun start e J => CoordinatorJob X start e J⟩
end Refine.MoulinMajorityFull.Online
