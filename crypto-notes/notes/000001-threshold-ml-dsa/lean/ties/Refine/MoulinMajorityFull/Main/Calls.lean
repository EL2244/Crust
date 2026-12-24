import Refine.MoulinMajorityFull.Proof.CallsBeneath
import Refine.MoulinMajorityFull.Proof.CallsModel
import Refine.MoulinMajorityFull.Proof.CallsMoves
import Refine.MoulinMajorityFull.Proof.CallsOpen
import Refine.MoulinMajorityFull.Proof.CallsSets
import Refine.MoulinMajorityFull.Proof.CallsStart
import Refine.MoulinMajorityFull.Proof.CallsTrust
import Refine.MoulinMajorityFull.Proof.PartySound
open MoulinMajority
/-! # The answers of the translated Signer's calls

The top `claims` binds, for a party's approvals and its calls on runs, what the game of the security theorems does not show:
the tests on the values that an operator names, the kind of the next step, and the error that a failing call names. It
also binds the tests on which a user's trust in a key rests. Proof.CallsSpec gives the answers and the limits. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical

theorem covered (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g) (g p q)
    (x : Public) (box : Box) (hg : RefTop.partyGood g) (h : partyR E g p q) (hc : q.calls < 2 ^ 39) (hsz : x.Sized box) :
    Stands (E g) { p with participant := { p.participant with host := (Host.enter p.participant.host box : Host) } }
      { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } := by
  have hmax : 2 ^ 39 < Usize.max := by rw [RefLen.usize_max hw]; norm_num
  refine ⟨RefCall.entered E hE h box, by rw [hE g]; exact h.2.1.1, by rw [hE g]; exact hg _, fun a b hx => ?_,
    lt_of_le_of_lt (CountedLen.waiting_len (p := p) h.1 h.2.2.2 h.2.2.1) (hc.trans hmax),
    lt_of_le_of_lt (CountedLen.phases_len (p := p) h.1 h.2.2.2 h.2.2.1) (hc.trans hmax)⟩
  have := hsz.1 a b hx
  rw [RefLen.usize_max hw]; omega

/-- The translated calls give their answers, and the model shows in the game what the answers show. -/
theorem claims : Claims where
  approvals X := {
    keyGeneration := fun _ _ h => keyGeneration_answers h
    message := fun _ _ h => message_answers h
    certificate := fun _ _ h => certificate_answers h
    resharing := fun _ _ h => resharing_answers h
    joining := fun _ _ h => joining_answers h }
  calls hw X := {
    start := fun _ _ h t y => start_answers hw h t false y
    join := fun _ _ h t y => start_answers hw h t true y
    openSigning := fun _ _ h => open_answers h
    step := fun _ _ h => step_answers h
    disclose := fun _ _ h => disclose_answers h }
  reads _ := reads
  values X := {
    ends := fun e => exists_imp_spec (from_end e)
    message := message_new_spec
    committee := committee_from_bytes_spec
    bears := bears_spec
    mayReshare := fun _ _ => may_reshare_to_spec
    kept := fun _ _ _ _ => reported_is_spec
    stored := from_stored_spec
    generated := generated_spec
    reshared := reshared_spec }
  trust _ := trusts
  sets _ := sets
  beneath _ := beneath
  model _ _ _ _ _ := model
  covered := covered
  runs := partyQParts_sound
end Refine.MoulinMajorityFull.Calls
