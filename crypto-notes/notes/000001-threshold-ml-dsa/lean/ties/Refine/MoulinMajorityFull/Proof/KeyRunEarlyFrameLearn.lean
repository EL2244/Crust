import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyHead
import Refine.MoulinMajorityFull.Proof.BatchSpreadFrame
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.QuorumWeight
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def FrameOf (H0 H : Here G) : Prop :=
  H.streams = H0.streams ∧ H.keys = H0.keys ∧ H.runs = H0.runs ∧ H.l.sid = H0.l.sid ∧ H.l.task = H0.l.task ∧ H.l.party = H0.l.party

omit X in
theorem FrameOf.trans {H0 H1 H2 : Here G} (a : FrameOf H0 H1) (b : FrameOf H1 H2) : FrameOf H0 H2 :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.trans a.2.2.2.2.2⟩

omit X in
theorem FrameOf.refl (H : Here G) : FrameOf H H := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

omit X in
theorem learns_tail_keeps {X : Tables} (K : Kem) (y : Landing G) (hy : y.n ≠ 0) (H : Here G) (l : Line) :
    Learns X (fun w => FrameOf H w.2 ∧ w.2.l.n = H.l.n) ((Here.takeTail K y).run H) l := by
  rw [takeTail_rest]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift]
  simp only [hy, false_and, if_false, StateT.run_pure, pure_bind]
  unfold tailRest
  simp only [StateT.run_bind, lift, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, hy, if_false]
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
  exact learns_pure ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem learns_frame_send (K : Kem) {H : Here G} (hn : H.l.n ≠ 0) (b : Message G) (echo lists spread step) (l : Line) :
    Learns X.toTables (fun v => ∀ r, v.1 = .done r → FrameOf H v.2 ∧ v.2.l.n = H.l.n + 1)
      (((partyRole K).oneRound b echo lists spread step).run H) l := by
  unfold Role.oneRound
  simp only [StateT.run_bind]
  refine Learns.bind (Q := fun v => ∀ y, v.1 = .done y → FrameOf H v.2 ∧ v.2.l.n = H.l.n + 1 ∧ y.n = H.l.n) ?_ ?_
  · intro _ v l' he y e
    obtain ⟨w, H'⟩ := v
    simp only at e
    subst e
    obtain ⟨hk, hn', hy⟩ := sendHead_kept X.toTables b echo lists spread step H H' y l l' hn he
    exact ⟨⟨(sendHead_keeps X.toTables b echo lists spread step H H' y l l' he).1, hk.keys, hk.runs, hk.sid, hk.t, hk.party⟩,
      hn', hy⟩
  · rintro ⟨y | m, H'⟩ l' a
    · obtain ⟨hF, hn', hy⟩ := a y rfl
      simp only [partyRole, map_eq_pure_bind]
      refine (learns_tail_keeps K y (by rw [hy]; exact hn) H' l').bind fun w _ hw => learns_pure fun r _ => ?_
      refine ⟨hF.trans hw.1, ?_⟩
      rw [hw.2]; exact hn'
    · exact learns_pure nofun

theorem learns_frame_early (K : Kem) {β : Type} (e : PreCommit G β) {H : Here G} (hn : H.l.n ≠ 0) (l : Line) :
    Learns X.toTables (fun v => ∀ b, v.1 = .done b → FrameOf H v.2 ∧ v.2.l.n ≠ 0) ((earlyP (partyRole K) e).run H) l := by
  induction e generalizing H l with
  | done b => exact learns_pure fun _ _ => ⟨FrameOf.refl H, hn⟩
  | fail =>
    intro _ v l' he
    simp [earlyP, StateT.run_lift, halt] at he
    rw [exec_pure] at he
    simp at he
  | ask x _ _ => exact nomatch x
  | send s k ih =>
    simp only [earlyP, StateT.run_bind, StateT.run_get, pure_bind]
    refine (learns_frame_send K hn _ _ _ _ _ l).bind fun v l' a => ?_
    obtain ⟨w, H'⟩ := v
    rcases w with ⟨r, lst⟩ | m
    · obtain ⟨hF, hn'⟩ := a _ rfl
      simp only [partyRole, StateT.run_bind, StateT.run_pure, pure_bind]
      exact (ih r lst (by simp only at hn'; omega) l').mono fun v h b hb => ⟨hF.trans (h b hb).1, (h b hb).2⟩
    · exact learns_pure fun _ h => nomatch h
end Refine.MoulinMajorityFull
