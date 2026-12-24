import Refine.MoulinMajorityFull.Proof.AuditLink
import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem b3_field_spec {x : link.Link} {H : Here G} (hx : LinkIs x H .shows) (hG : G.Ok) (ht : H.l.task.Ok)
    (hb : H.l.task.receivers = ∅) (hk0 : H.l.task.slots = 0) (hK : H.l.task.attempts ≤ 32) (hrnd : H.l.party ∈ H.l.task.rounders → Audit.Rounder X.toTables H)
    {cls : params.Params} (hc : ClassReads cls (G.params H.l.task.committee)) {a2 a3 : Std.Array U8 64#usize}
    (hr : bytes a2.val = H.l.sid) (hnu : bytes a3.val = H.l.ditherSalt) {pts : dealt.Points} {n n' : ℕ}
    (hp : Audit.Tab Audit.IsP pts.kept.val n fun j => (H.l.task.plan.points H.l.task H.l.party H.own true j).1)
    (hq : Audit.Tab Audit.IsQ pts.kept_q.val n' fun j => (H.l.task.plan.points H.l.task H.l.party H.own true j).2)
    (h1 : 5632 * H.l.task.attempts ≤ n) (h2 : 5632 * H.l.task.attempts ≤ n') {count : Usize} (hcount : count.val = 5632 * H.l.task.attempts) :
    batch.field_of (some x) { params := cls, f := fOf H.l.task, rid := a2, first_salt := a3 } pts count ⦃ v => bytes v.val =
      if H.l.party ∈ H.l.task.rounders then MoulinMajority.pack [(true, 5632 * H.l.task.attempts)] (H.l.task.plan.roundingMessage H.l.task H.l.party H.own) else [] ⦄ := by
  have hpl := hp.1
  have hql := hq.1
  unfold batch.field_of
  step*
  have hs : s.val = pts.kept.val.take (5632 * H.l.task.attempts) := by rw [s_post, v_post, hcount]; simp [List.slice]
  have hs1 : s1.val = pts.kept_q.val.take (5632 * H.l.task.attempts) := by rw [s1_post, v1_post, hcount]; simp [List.slice]
  have hps : Audit.Tab Audit.IsP s.val (5632 * H.l.task.attempts)
      (fun j => (H.l.task.plan.points H.l.task H.l.party H.own true j).1) := by rw [hs]; exact hp.take h1
  have hqs : Audit.Tab Audit.IsQ s1.val (5632 * H.l.task.attempts)
      (fun j => (H.l.task.plan.points H.l.task H.l.party H.own true j).2) := by rw [hs1]; exact hq.take h2
  have e : 5632 * H.l.task.attempts = 2816 * H.l.task.candidates := by rw [cands_two hk0]; ring
  rw [e, ← Plan.cx_plain hk0] at hps hqs
  rw [e]
  exact Audit.field_meets hx hG ht hb hK hrnd _ ⟨Audit.ClassReads.is hc, fOf_val hx.group, hr, hnu⟩ H.l.task.plan s s1 hps hqs
end Refine.MoulinMajorityFull.Batch
