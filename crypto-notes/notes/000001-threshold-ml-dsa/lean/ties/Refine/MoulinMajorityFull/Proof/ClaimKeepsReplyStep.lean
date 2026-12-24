import Refine.MoulinMajorityFull.Proof.PartyQ
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
variable {B W : Type}

abbrev SignerQ.entered (q : SignerQ B W) (box : Box) : SignerQ B W :=
  { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }

theorem q_step_advance (pq : QParts B W) (X : Tables) (y : Handle) (cm pr : Bytes) (n : ℕ) (box : Box) (q : SignerQ B W)
    (hc : q.calls < 2 ^ 39) (hn : y.1 = q.number) (hs : q.party.host.sound = true) {o : ℕ} {ch : Chain (DutyQ B W)}
    (hw : q.party.waiting y.2 = some (o, n, ch)) (hmax : n < Aeneas.Std.Usize.max) :
    SignerQ.call pq X (.step y cm pr n) box q =
      (fun z => (SignerQ.stepShown (SignerQ.marking z.2.host z.1), { q.entered box with party := z.2 })) <$>
        ({ (q.entered box).party with waiting := Function.update (q.entered box).party.waiting y.2 none }).advance
          (pq.run X) y.2 o ch (n + 1) (some (some (cm, pr, n))) := by
  unfold SignerQ.call
  rw [if_neg (not_not.2 hc)]
  show SignerQ.step _ _ y cm pr n = _
  unfold SignerQ.step SignerQ.own
  rw [if_pos hn]
  unfold PartyQ.step PartyQ.sound
  have hs1 : (q.party.host.enter box).sound = true := hs
  simp only [hs1, if_true]
  have hw1 : (q.entered box).party.waiting y.2 = some (o, n, ch) := hw
  rw [hw1]
  simp [hmax]
theorem advance_of_step (run : RunQ (DutyQ B W) B) (m : PartyQ (DutyQ B W) B ApprovalsQ) (r owner next : ℕ)
    (c : Chain (DutyQ B W)) (got : Option Got) (hs : m.host.sound = true) {stood : Stood (DoneQ B) EndQ}
    {c' : Chain (DutyQ B W)} {h' : Host} (hc : c.step run m.host got = .ok (stood, c', h')) (hfit : PartyQ.Fits stood c') :
    m.advance run r owner c next got =
      .ok (match (m.afterStep stood h').sound with
        | (.error e, m') => (.error e, m')
        | (.ok (), m') => m'.settle r owner next c' stood) := by
  unfold PartyQ.advance PartyQ.sound
  simp only [hs, if_true]
  rw [hc]
  simp [hfit]
  split_ifs <;> rfl
end Refine.MoulinMajorityFull
