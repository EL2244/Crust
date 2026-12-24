import Refine.MoulinMajorityFull.Proof.AuditLink
import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
open Common
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure EarlyFrame (H H' : Here G) : Prop where
  (t : H'.l.task = H.l.task) (party : H'.l.party = H.l.party) (attempts : H'.l.attempts = H.l.attempts) (start : H'.l.start = H.l.start)
  (sid : H'.l.sid = H.l.sid) (bare : H'.bare = H.bare) (keys : H'.keys = H.keys) (runs : H'.runs = H.runs)
  (seeds : H'.seeds = H.seeds) (named : H'.streams = H.streams)

namespace Party
def At (H0 : Here G) (n : ℕ) (x : link.Link) (H : Here G) : Prop :=
  MRel .shows H0.bare H0.l.task H0.l.party x H ∧ EarlyFrame H0 H ∧ H.l.n + 1 = n ∧ H.past.length = H.l.n ∧
    (n ≤ 2 → H.own = H0.own) ∧ (3 ≤ n → H.l.party ∈ H.l.task.rounders → Audit.Rounder X.toTables H) ∧
    (4 ≤ n → H.l.audited = (H.reply 3).audited)
def Mid (H0 : Here G) (_ : link.received.Received) (x : link.Link) (H : Here G) : Prop := At H0 5 x H
def sidOf (H : Here G) : Bytes := H.l.sid
def nuOf (H : Here G) : Bytes := H.l.ditherSalt
def rOf (H : Here G) : Broadcast G := H.reply 3
def wordOf (H : Here G) : Vals := (H.reply 4).word
def DyAt (_ : Here G) (_ : ℕ → Fq) : Prop := True
end Party

theorem party_audit4 (H0 : Here G) (cls : params.Params) :
    Audit4Law link.Link.Insts.Moulin_majority_fullBatchPreparing (·.line) (partyRole X.K) (Party.At H0) (Party.Mid H0) H0.l.task cls none
      Party.nuOf Party.DyAt 0 Party.rOf Party.wordOf := by
  intro x s a2 a3 drawn dy dyv ld4 hm _ _ _ _ _ _ _
  exact ⟨_, _, rfl, rfl, hm, rfl, rfl, rfl, trivial, rfl⟩

def RounderStart (H0 : Here G) : Prop := Audit.Seeded H0 ∧
  (∀ j ∈ H0.l.task.rounders.erase H0.l.party, (H0.runs j).length = 64) ∧
  (∀ j ∈ H0.l.task.rounders.erase H0.l.party, ∀ n : Fin (2 ^ 21),
    (H0.own.streams j).1 .rounding n = Audit.padAt X.toTables H0 j H0.l.party j n ∧
    (H0.own.streams j).2 .rounding n = Audit.padAt X.toTables H0 j j H0.l.party n) ∧
  ∀ j ∈ H0.l.task.rounders.erase H0.l.party,
    (Audit.padStream X.toTables H0 "round pad" j (min H0.l.party j) (max H0.l.party j)).Unspent' Moulin.P 0 (2816 * H0.l.task.candidates) ∧
    (Audit.padStream X.toTables H0 "field pad" j (min H0.l.party j) (max H0.l.party j)).Unspent' q 0 (2816 * H0.l.task.candidates)

structure Start (H0 : Here G) : Prop where
  (ok : G.Ok) (n : H0.l.n = 1) (past : H0.past.length = 1) (notMake : ¬ (H0.l.task matches .keygen _))
  (rounder : H0.l.party ∈ H0.l.task.rounders → RounderStart H0)
  (keys : H0.bare = false → ∀ j ∈ H0.l.task.partyList.erase H0.l.party, (H0.keys j).length = 64)
  (batch : ∃ S key, H0.l.task = .batch S key H0.l.task.attempts)
  (dealKeys : ∀ b, DealKeys H0 b)
  (wide : System.Platform.numBits = 64)

theorem Start.k0 {H0 : Here G} (h : Start H0) : H0.l.task.slots = 0 := h.batch.elim fun _ h => h.elim fun _ h => k_two h
structure EarlyStart (H : Here G) : Prop where
  (n : H.l.n = 1) (past : H.past.length = 1) (start : H.l.start = 0) (attempts : H.l.attempts = 0)
  (fits : LinkFits H.l.task) (arcs : ArcsGood H) (showArcs : H.l.party ∈ H.l.task.dealers → ∀ f < 32, ShowArcs H f)
  (runs : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
  (showLen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
  (rounder : H.l.party ∈ H.l.task.rounders → RounderStart H)
  (keys : H.bare = false → ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
  (dealKeys : ∀ b, DealKeys H b) (wide : System.Platform.numBits = 64)

end Refine.MoulinMajorityFull.Batch
