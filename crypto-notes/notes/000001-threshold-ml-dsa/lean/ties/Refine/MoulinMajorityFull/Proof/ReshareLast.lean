import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkForm
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.ReshareLate
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
variable {G : Setup} [X : MoulinMajority.Rust.Ext]

omit X in
theorem LinkIs.sent {x : link.Link} {H : Here G} {s : Stage} (h : LinkIs x H s) {step : Step}
    (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) : LinkIs x (sentRun H b echo lists spread step) s :=
  ⟨h.group, h.place, h.keys, h.sid, h.digest, h.round, h.runs, h.erased, h.early, h.seeds, h.mode, h.showing⟩

theorem last_meets (gok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hnp : NewPoints H.l.task) (hs : Small H.l.task) {keep : OutputShares} {sn : Outgoing G OutputShares} {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hF : Round X.toTables fs dt H (sn.body keep) sn.echo sn.lists sn.spread sn.step) (hfit : FormFits fs H sn.step)
    (hno : ¬ HasReply (H.staged sn.step)) :
    Meets X.toTables (·.line) endKind (do let v ← x.last (alloc.vec.Vec.deref fs) dt; ok (core.result.Result.Ok v, x))
      ((lateRound (partyRole X.K) keep sn).run H) x.line fun r x' v => ∃ b, r = .Ok b ∧ x' = x ∧ ∃ m, v.1 = .last m ∧
        m = bytes b.val ∧ v.2 = sentRun H (sn.body keep) sn.echo sn.lists sn.spread sn.step := by
  obtain ⟨m, em, hm⟩ := spec_imp_exists (Link.last_spec gok hx ht hnp hs hF hfit)
  simp only [HasReply, Bool.not_eq_false] at hno
  rw [em, bind_tc_ok]
  have hhead : ((Here.sendHead (sn.body keep) sn.echo sn.lists sn.spread sn.step).run H : Prg _) =
      (do let m ← (H.staged sn.step).message (sn.body keep)
          pure (Last.last m, sentRun H (sn.body keep) sn.echo sn.lists sn.spread sn.step)) := by
    simp only [Here.sendHead, StateT.run_bind, StateT.run_get, StateT.run_set, lift, StateT.run_lift, pure_bind,
      LawfulMonad.bind_assoc]
    refine bind_congr fun m => ?_
    rw [if_pos (by exact hno)]
    rfl
  simp only [lateRound, Role.oneRound, partyRole, StateT.run_bind, hhead, LawfulMonad.bind_assoc, pure_bind, StateT.run_pure]
  refine meets_of_ends (a := (Last.last (bytes m.val), sentRun H (sn.body keep) sn.echo sn.lists sn.spread sn.step)) ?_ rfl rfl
    ⟨m, rfl, rfl, _, rfl, rfl, rfl⟩
  exact endsP_bind_ok (hm x.line) (endsP_pure _ _)
end Refine.MoulinMajorityFull
