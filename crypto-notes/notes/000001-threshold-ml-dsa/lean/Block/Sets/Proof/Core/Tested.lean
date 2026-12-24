import Block.Proof.Core.Tested
import Block.Sets.Statement
import Block.Sets.Proof.Core.Commit
/-! # The second online round -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ} {a : Slot} {W : Fin 768 → Fp}

/-- On the core's secrets, the test row gives the signer's value of `v`. -/
theorem Joint.Facts.sum_test (F : J.Facts O Q) {old k pub d dw} (hb : J.p.batch sid = some (old, k, pub, .ready d dw))
    (χ : Moulin.F) (ν : ℕ → Noise) (c : Poly) : let x := (J.plus O χ ν).batch sid
    vConst (row sid) c d + ∑ j, vCoef (row sid) c d j * (x.tries a).test (row sid) x.M.1 j = J.trueV sid a c := by
  intro x
  rw [Try.sum_test _ (row_scales sid) c (s := J.s) (by rw [((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).1]; exact sub_add_cancel _ _),
    Joint.trueV]
  rfl
theorem test_refused {p : Public}
    (h : ¬ ((∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ msg, p.tries sid a = .opened msg)) :
    (∀ u, real O Q (.test sid a W) (p, u) = PMF.pure (none, p, u)) ∧ ∀ n, simulate Q (.test sid a W) (p, n) = pure (none, p, n) := by
  refine ⟨fun u => ?_, fun n => ?_⟩
  · simp only [real, answer]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, ‹_›⟩ h
    · rfl
  · simp only [simulate]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, ‹_›⟩ h
    · rfl
variable {old : ℕ} {k : lines18.Pub} {pub : Slot → Digits} {d : KeyVec} {dw : Slot → Fin 768 → Fp} {msg : Bytes}
theorem real_test_none {p : Public} (hb : p.batch sid = some (old, k, pub, .ready d dw)) (ht : p.tries sid a = .opened msg)
    (hp : pickAt O sid (p.key.getD default) msg (unpack W + pub a) = none) (u) :
    real O Q (.test sid a W) (p, u) = PMF.pure (none, p.setTry sid a .done, u) := by
  simp only [real, answer, hb, ht, fix_bind, fix_pickOn, PMF.pure_bind, hp, fix_pure]
theorem real_test_some {p : Public} (hb : p.batch sid = some (old, k, pub, .ready d dw)) (ht : p.tries sid a = .opened msg) {c}
    (hp : pickAt O sid (p.key.getD default) msg (unpack W + pub a) = some c) (u) :
    real O Q (.test sid a W) (p, u) = PMF.pure (some (Field.v.of (∑ j, vCoef (row sid) c.c d j *
      ((u.batch sid).tries a).test (row sid) (u.batch sid).M.1 j)), p.setTry sid a (.tested W c.c), u) := by
  simp only [real, answer, hb, ht, fix_bind, fix_pickOn, PMF.pure_bind, hp, fix_pure]
theorem both_test_none (hb : J.p.batch sid = some (old, k, pub, .ready d dw)) (ht : J.p.tries sid a = .opened msg)
    (hp : pickAt O sid (J.p.key.getD default) msg (unpack W + pub a) = none) :
    both O Q (.test sid a W) J = PMF.pure (none, ⟨J.p.setTry sid a .done, J.n, J.s, J.box⟩) := by
  rw [both_eq]
  simp only [simulate, hb, ht, srv_bind, srv_pickOn, PMF.pure_bind, hp, srv_pure, PMF.pure_map]
/-- The state after a test on the challenge `c`. -/
def Joint.tested (O : Table) (J : Joint) (sid : ℕ) (a : Slot) (W dw : Fin 768 → Fp) (pub : Digits) (msg : Bytes) (c : Poly) : Joint :=
  let x := J.n.tries sid a
  J.move sid a (.tested W c) J.p.signed { x with v := J.trueV sid a c, ok := W = dw + x.mw }
    (.tested (pickAt O sid (J.p.key.getD default) msg (unpack (dw + x.mw) + pub)) c (J.trueV sid a c)) J.box.log
theorem both_test_some (F : J.Facts O Q) (hb : J.p.batch sid = some (old, k, pub, .ready d dw)) (ht : J.p.tries sid a = .opened msg) {c}
    (hp : pickAt O sid (J.p.key.getD default) msg (unpack W + pub a) = some c) :
    both O Q (.test sid a W) J = PMF.pure (some (Field.v.of (J.trueV sid a c.c - vConst (row sid) c.c d)),
      J.tested O sid a W (dw a) (pub a) msg c.c) := by
  have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
  simp only [Joint.Fits, ht] at fit
  have h := F.held hb a
  rw [both_eq]
  simp only [simulate, hb, ht, srv_bind, srv_pickOn, PMF.pure_bind, hp, srv_test h fit.2, Joint.tested, Joint.move,
    Joint.trueV, srv_pure, PMF.pure_map, Option.getD_some]
  rfl

theorem step_test (sid a W) : Step (.test sid a W) := fun O Q => by
  refine ⟨fun J F ν G hG => ?_, fun J F => ?_, fun p u u' h G hG => ?_⟩
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ msg, J.p.tries sid a = .opened msg
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, msg, ht⟩ := c
      cases hp : pickAt O sid (J.p.key.getD default) msg (unpack W + pub a) with
      | none =>
        simp only [real_test_none hb ht hp, both_test_none hb ht hp, mean_pure]
        refine le_trans (mean_mono _ fun n _ => le_of_eq ?_) ((le_after O hG ν sid _).trans le_self_add)
        have := (J.moves_same (sid := sid) (a := a) .done).agree (O := O) n.1 ν n.2 (n.2.2.2 a) (by
          simp only [Public.setTry_self]; exact ⟨rfl, rfl, rfl, rfl, trivial⟩)
        rw [noise_self] at this
        exact hG.agree _ _ _ _ this
      | some c =>
        simp only [real_test_some hb ht hp, both_test_some F hb ht hp, mean_pure]
        refine le_trans (mean_mono _ fun n _ => le_of_eq ?_) ((le_after O hG ν sid _).trans le_self_add)
        have m : J.Moves (J.tested O sid a W (dw a) (pub a) msg c.c) sid a := J.moves_move (F.held hb a) rfl
        have := m.agree (O := O) n.1 ν n.2 (n.2.2.2 a) (by
          simp only [Joint.keys, Joint.tested, Joint.move, Public.setTry, update_self, ht]; exact .rfl' ..)
        rw [noise_self] at this
        rw [eq_sub_of_add_eq' (F.sum_test hb n.1 _ c.c)]
        exact hG.agree _ _ _ _ this
    · exact couples_of_refused O Q J ν hG none (test_refused c).1 (by rw [both_eq, (test_refused (O := O) c).2, srv_pure, PMF.pure_map])
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ msg, J.p.tries sid a = .opened msg
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, msg, ht⟩ := c
      have log {J' : Joint} (m : J.Moves J' sid a) (e : J'.box.log = J.box.log) (e' : J'.p.signed = J.p.signed)
          (n : J'.p.tries sid a ≠ .fresh) :
          J'.box.log.map Prod.fst = J'.p.signed ∧ (J'.box.log.length : ℝ≥0∞) + J'.p.unopened ≤ lines18.m * J'.p.count.2 := by
        rw [e, e', m.p.count]
        exact ⟨F.log.1, (add_le_add le_rfl (le_self_add.trans (m.p.unopened n (by rw [hb]; rfl)))).trans F.log.2⟩
      intro r hr
      cases hp : pickAt O sid (J.p.key.getD default) msg (unpack W + pub a) with
      | none =>
        rw [both_test_none hb ht hp, PMF.mem_support_pure_iff] at hr
        subst hr
        have m := J.moves_same (sid := sid) (a := a) .done
        refine ⟨m.facts F hb ?_ (log m rfl rfl (by simp [Public.setTry])), m.p.budget (by rw [ht]; exact ⟨nofun, nofun⟩) rfl (by rw [hb]; rfl) zero_le⟩
        simp only [Joint.Fits, Public.setTry_self]
      | some c =>
        rw [both_test_some F hb ht hp, PMF.mem_support_pure_iff] at hr
        subst hr
        have h := F.held hb a
        have m : J.Moves (J.tested O sid a W (dw a) (pub a) msg c.c) sid a := J.moves_move h rfl
        have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
        simp only [Joint.Fits, ht] at fit
        refine ⟨m.facts F hb ?_ (log m rfl rfl (by simp [Joint.tested, Joint.move, Public.setTry])),
          m.p.budget (by rw [ht]; exact ⟨nofun, nofun⟩) rfl (by rw [hb]; rfl) zero_le⟩
        simp only [Joint.Fits, Joint.trueV, m.A, m.s]
        simp only [Joint.tested, Joint.held_move h]
        simp only [Joint.move, Public.setTry, Notes.setTry, update_self]
        exact ⟨fit.1, rfl, trivial, _, rfl, fun e => ⟨c, by rw [← e]; exact hp, rfl⟩⟩
    · exact keeps_of_refused F (by rw [both_eq, (test_refused (O := O) c).2, srv_pure, PMF.pure_map]) rfl
  · by_cases c : (∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ msg, p.tries sid a = .opened msg
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, msg, ht⟩ := c
      have s := (h.batch sid _ hb).2.2.2 a
      rw [ht] at s
      cases hp : pickAt O sid (p.key.getD default) msg (unpack W + pub a) with
      | none =>
        rw [real_test_none hb ht hp, real_test_none hb ht hp, mean_pure, mean_pure]
        refine hG.agree _ _ _ _ (h.moves (p.moves_set _ p.signed) fun _ => ?_)
        simp only [Public.setTry_self]; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, trivial⟩
      | some c =>
        rw [real_test_some hb ht hp, real_test_some hb ht hp, mean_pure, mean_pure]
        simp only [Try.test, s.1, s.2.1, s.2.2.1, (h.batch sid _ hb).1]
        refine hG.agree _ _ _ _ (h.moves (p.moves_set _ p.signed) fun _ => ?_)
        simp only [Public.setTry_self]; exact s
    · rw [(test_refused c).1, (test_refused c).1, mean_pure, mean_pure]; exact hG.agree _ _ _ _ h
end Block.Sets.Core
