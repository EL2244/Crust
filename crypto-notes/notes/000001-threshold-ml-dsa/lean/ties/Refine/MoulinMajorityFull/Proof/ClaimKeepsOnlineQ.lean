import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.PartyCalls
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {B W : Type} {X : Tables}

theorem openOnline_quiet (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (q : SignerQ B W) (b : ℕ × ℕ) (o : Bytes)
    (hcl : q.party.host.sound = false → (∀ c, q.party.waiting c = none) ∧ ∀ r, q.party.ready r = none)
    (hno : q.party.host.sound = true → ∀ bn rid tries m rb, q.own b = some bn →
      (decodeParts o).filter (·.length = 3) = some [rid, tries, m] → q.party.ready bn = some rb →
      ¬ (ops.sid rb = rid ∧ (q.messages (SignerQ.approval X (ops.keyShare rb) m)).isSome)) :
    q.openOnline X ops run b o = .ok (.started none none, q) := by
  unfold SignerQ.openOnline PartyQ.sound
  cases hs : q.party.host.sound with
  | false =>
    obtain ⟨hw, hr⟩ := hcl hs
    have e : ({ q.party with waiting := fun _ => none, ready := fun _ => none } : PartyQ (DutyQ B W) B ApprovalsQ) = q.party := by
      cases hm : q.party; simp only [hm] at hw hr ⊢; congr <;> funext x <;> simp [hw, hr]
    rw [e]; rfl
  | true =>
    simp only [if_true]
    split
    · rename_i bn rid tries m h1 h2
      split
      · rename_i rb h3
        rw [if_neg (hno hs bn rid tries m rb h1 h2 h3)]; rfl
      · rfl
    · rfl

theorem openOnline_refused (ops : ReadyOps B W) (run : RunQ (DutyQ B W) B) (q : SignerQ B W) (b : ℕ × ℕ) (o : Bytes)
    (rid tries m : Bytes) (rb : B) (e : EndQ) (hs : q.party.host.sound = true) (hown : q.own b = some b.2)
    (hdec : decodeParts o = some [rid, tries, m]) (hr : q.party.ready b.2 = some rb) (hrid : ops.sid rb = rid)
    (hap : (q.messages (SignerQ.approval X (ops.keyShare rb) m)).isSome = true)
    (htake : ops.take rb (q.party.messages (SignerQ.approval X (ops.keyShare rb) m)) tries m = some (.error e)) :
    q.openOnline X ops run b o = .ok (.started none none, q) := by
  unfold SignerQ.openOnline PartyQ.sound
  simp only [hs, if_true]
  have hf : (decodeParts o).filter (·.length = 3) = some [rid, tries, m] := by rw [hdec]; rfl
  rw [hown, hf]
  simp only [hr, hrid, hap, and_self, if_true]
  unfold SignerQ.online
  simp only [hr, hrid, ne_eq, not_true_eq_false, if_false, htake, pure_bind]
  rfl
end Refine.MoulinMajorityFull
