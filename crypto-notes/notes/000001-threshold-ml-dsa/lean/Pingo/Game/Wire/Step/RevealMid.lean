import Pingo.Game.Wire.Step.RevealBase
import Pingo.Game.Wire.Step.Block

/-! # Pingo: the calls of Reveal keep what holds inside a step of a block -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s : Mir Γ} {L : Rec Γ} {J : Job Γ}

theorem Mid.held {c n Y j x m tr b v} (M : Mid X h c n Y j x m tr b s L v) : X.Held h s L := ⟨M.fine, M.tabs, M.names⟩
theorem Job.about {s' : Mir Γ} (B : s'.ledger.place J.ct = some (J.pid, J.b, J.Y)) {y} (v : J.all (.call y)) :
    (Ledger.about s'.ledger y = none ∧ Ledger.spot s'.ledger y = none) ∨
      Ledger.about s'.ledger y = some (J.pid, J.j) ∧ Ledger.spot s'.ledger y = some (J.pid, J.b, J.j) := by
  simp only [Job.all, Job.enters, Job.opens, Touch.call.injEq] at v
  rcases v with (rfl | rfl) | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Ledger.about, Ledger.spot, B]
theorem Mid.revealed {c n x m v s' L'} (M : Mid X h c n J.Y J.j x m J.tr J.b s L v) (hx : x.pid = J.pid)
    (ch : Change X.C J.all s L h s' L' h) (H : X.Held h s' L') (S : Shut X.C s')
    (B : s'.ledger.place J.ct = some (J.pid, J.b, J.Y)) : Mid X h c n J.Y J.j x m J.tr J.b s' L' v := by
  have d : s'.book.desk = s.book.desk := funext fun i =>
    desk_ext (fun n => (ch.pool i n).resolve_right (by simp)) fun n => (ch.approved i n).resolve_right (by simp)
  have e : s'.book.begun = s.book.begun := funext₂ fun i n =>
    propext ⟨fun q => ((ch.begun i n).2 q).resolve_right (by simp), (ch.begun i n).1⟩
  have far {i n' r} (p : (s.book.desk i).pool n' = some r) (q : (i, n') ≠ (J.Y.S J.j, n)) pid (hp : pid ∈ pidOf r.stage) y
      (v : J.all (.call y)) : Ledger.about s'.ledger y ≠ some (pid, r.j) := by
    have := M.far p q pid hp
    rcases Job.about B v with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
    · simp
    · rw [← hx]; exact fun e => this (Option.some.inj e).symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, K⟩ := M.own
  refine ⟨H.fine, H.tabs, S, H.names, d ▸ M.pool, fun i n' r p => ?_, by rw [d, e]; exact M.approved,
    ⟨a1, ch.legal.layout_later ch.suffix a2, a3, a4, a5.frame ch, a6, ch.turned a7, fun b' hb => ?_⟩, M.same.pub, fun i hi => ?_, ?_,
    M.same.corrupt, e ▸ M.same.begun, d ▸ M.same.approved, M.same.quiet⟩
  · rw [d] at p
    obtain ⟨a, b, c, d', k⟩ := M.runs i n' r p
    exact ⟨a, b, e ▸ c, d', fun q => (k q).frame ch fun pid hp => ⟨far p q pid hp, by simp, by simp⟩⟩
  · by_cases q : b' = J.b
    · subst q; simp only [update_self]; trivial
    · refine (K b' hb).frame ch fun y v => ?_
      rcases Job.about B v with ⟨-, a⟩ | ⟨-, a⟩ <;> simp [a, Ne.symm q]
  · obtain ⟨s1, s2, s3, s4⟩ := M.same.state i hi
    rw [d]
    refine ⟨s1, s2, s3, fun n' => ?_⟩
    by_cases q : (i, n') = (J.Y.S J.j, n)
    · cases q
      have := s4 n
      rw [M.pool] at this ⊢
      rintro _ ⟨⟩
      obtain ⟨u, u'⟩ := this x.pid rfl
      refine ⟨fun b k => (u b k).trans ?_, fun b q => (u' b (ch.old q (by simp))).trans ?_⟩
      · rcases ch.att x.pid b k J.j with q | q | ⟨_, q⟩ | ⟨_, q⟩
        exacts [q.symm, absurd (ch.new q) (by simp), absurd (ch.new q) (by simp), absurd (ch.new q) (by simp)]
      · exact ((ch.sd x.pid b J.j).resolve_right fun q => absurd (ch.new q) (by simp)).symm
    · exact (s4 n').frame ch fun r p pid hp => far p q pid hp
  · have st : s'.book.started = s.book.started := funext₃ fun p Y i =>
      propext ⟨fun q => ((ch.started p Y i).2 q).resolve_right (by simp), (ch.started p Y i).1⟩
    have pa : s'.book.passed = s.book.passed := funext₃ fun p Y i => (ch.passed p Y i).resolve_right (by simp)
    rw [st, pa, ch.tapes, ch.fair]; exact M.same.shared
end Pingo.Game
