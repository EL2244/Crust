import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyStoreFreshView
import Refine.MoulinMajorityFull.Proof.ClaimSideOwners
import Refine.MoulinMajorityFull.Proof.JoinBatchKeyed
import Refine.MoulinMajorityFull.Proof.JoinReportSpec
import Refine.MoulinMajorityFull.Proof.JoinSaved
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

structure RelaySide (s : St G) : Prop where
  batch : ∀ h p, s.procs h = some p → ∀ e ∈ p.runs, e.2.kind = 2 → ∃ x ∈ s.stored, x.host = h ∧ x.party = e.2.party ∧
    x.committee = e.2.parts.getD 3 [] ∧ x.called = e.2.parts.getD 5 []
  once : s.stored.Pairwise fun x y => ¬ (x.host = y.host ∧ x.committee = y.committee)
  homes : ∀ x ∈ s.stored, ∃ y ∈ s.committees, y.1 = G.committee x.party ∧ y.2.2 = x.committee
  keygen : ∀ h p, s.procs h = some p → ∀ e ∈ p.runs, e.2.kind = 1 ∨ e.2.kind = 4 →
    ∃ y ∈ s.committees, y.1 = G.committee e.2.party ∧ y.2.2 = e.2.storedUnder

def PartsKept (s : St G) : Prop := ∀ h p, s.procs h = some p → ∀ e ∈ p.runs, RunParts e.2

structure LogSide {P : Program G} {X : Tables} (s : St G) (w : World P X) : Prop where
  batch : ∀ h p, s.procs h = some p → ∀ e ∈ p.runs, e.2.kind = 1 ∨ e.2.kind = 2 ∨ e.2.kind = 4 →
    ∃ d, (h, (w.started h).1, (p.number, e.1), d) ∈ w.ledger.runs ∧ decodeParts d = some e.2.parts
  fresh : ∀ h p, s.procs h = some p → ∀ y d, (h, (w.started h).1, y, d) ∈ w.ledger.runs → y.2 ≤ p.started
  once : ∀ h n y d d', (h, n, y, d) ∈ w.ledger.runs → (h, n, y, d') ∈ w.ledger.runs → d = d'

variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

structure Side (X : Tables) (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) : Prop where
  relay : RelaySide t.st
  log : LogSide t.st w
  keyed : BatchKeyed t.below
  keysMade : KeysMade t.below
  owners : OwnersS t.st
  long : PairsLong t.below.2.1
  runParts : PartsKept t.st
  packs : PacksKept t.st

def StepKeepsS (d : Drawn) (x : Move G) : Prop :=
  ∀ n (w : World (partyQ (G := G) pq) (Tables.of k r d)) t hist u, Tied k N fin out last (Tables.of k r d) pq n hist w t →
    Side k N fin out last pq (Tables.of k r d) w t → NamesSeen (Tables.of k r d) hist t →
    (x.isOra = false → n < M) → ∀ res ∈ ((fedQ k N fin out last).step (Tables.of k r d) x u t).support,
      ¬ Stop (Tables.of k r d) x u hist res.2.2 → (World.move k N (partyQ pq) (Tables.of k r d) u x w).1 = res.1 ∧
        Tied k N fin out last (Tables.of k r d) pq (n + (!x.isOra).toNat) (x.keep hist res.2.2)
          (World.move k N (partyQ pq) (Tables.of k r d) u x w).2 res.2.1
theorem StepKeeps.side {d : Drawn} {x : Move G} (h : StepKeeps k N fin out last pq r M d x) :
    StepKeepsS k N fin out last pq r M d x := fun n w t hist u ht _ _ => h n w t hist u ht
end Refine.MoulinMajorityFull
