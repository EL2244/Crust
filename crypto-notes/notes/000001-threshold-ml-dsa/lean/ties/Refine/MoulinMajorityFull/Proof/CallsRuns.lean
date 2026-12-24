import Refine.MoulinMajorityFull.Proof.CallsSpec
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealSend
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedShapeCalls
import Refine.MoulinMajorityFull.Proof.PartyRefOnlineSigner
import Refine.MoulinMajorityFull.Proof.PartyRefOnlineTie
import Refine.MoulinMajorityFull.Proof.PartyRefStart
import Refine.MoulinMajorityFull.Proof.QuorumOf
open Refine.MoulinMajorityFull.RefOnline Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signing
/-! # The translated step and disclose give their answers, and each end of a run names its error -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
open Refine.MoulinMajorityFull.RefRuns
variable {X : Rust.Ext} {p : Signer} {q : State}

theorem from_end (e : End) : ∃ r, error.Error.Insts.CoreConvertFromEnd.from e = ok r ∧ errorOf (Parts.endQ e) = some r := by
  rcases e with t | _ | _ | _ | _ | _ | _
  · cases t <;> exact ⟨_, rfl, rfl⟩
  all_goals exact ⟨_, rfl, rfl⟩
theorem residual_end {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      error.Error.Insts.CoreConvertFromEnd (.Err e) ⦃ out => ∃ r, out = .Err r ∧ errorOf (Parts.endQ e) = some r ⦄ := by
  obtain ⟨v, hv, he⟩ := from_end e
  exact spec_mono (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual_Err.spec T _ e v hv)
    fun out h => ⟨v, h, he⟩

set_option maxHeartbeats 2000000 in
theorem step_answers (hs : Stands X p q) (h : signer.party.Run) (reply : link.Reply) (y)
    (hq : step (Parts.run X) q (handle h) (bytes reply.common.val.val) (bytes reply.private.val) reply.round.val = .ok y) :
    (haveI := X; Signer.step p h reply) ⦃ r => Answered X kind r y ⦄ := by
  have hp := hs.holds
  obtain ⟨i, r⟩ := h
  unfold Signer.step
  rw [signer_own, bind_tc_ok]
  unfold step at hq
  by_cases hi : i = p.number
  · have hqn : UScalar.val i = q.number := by rw [hi]; exact hp.number
    have eo : q.own (handle (i, r)) = some (Rel.num r) := if_pos hqn
    rw [eo] at hq
    simp only [map_eq_pure_bind] at hq
    obtain ⟨z, hz, hy⟩ := okKeeps_bind_eq hq
    have hy' := (Result.ok_injective hy).symm
    subst hy'
    simp only [if_pos hi, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (step_ref X (Ref.dutyFun (X := X)) hp.party r reply hs.waiting.le hz) fun w hw => ?_
    obtain ⟨sw, pw⟩ := w
    obtain ⟨hsw, hpw⟩ := hw
    obtain ⟨zs, zq⟩ := z
    dsimp only at hsw hpw
    cases sw with
    | Err e =>
      cases zs with
      | ok s => exact absurd hsw (by simp [ResIs])
      | error e' =>
        obtain rfl : Parts.endQ e = e' := hsw
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine spec_bind (residual_end e) fun v ⟨r, hr, he⟩ => (spec_ok _).2 ?_
        subst hr
        exact ⟨congrArg _ he, { hp with party := hpw }⟩
    | Ok st =>
      cases zs with
      | error e' => exact absurd hsw (by simp [ResIs])
      | ok s =>
        obtain rfl := stepIs_eq hsw
        have hp' : Rel.SignerIs X.toTables (Parts.DutyIs X) (@host.ChainDone.runOn X) { p with participant := pw }
            { q with party := zq } := { hp with party := hpw }
        cases st
        case Report =>
          simp only [Std.uncurry_apply_pair, participant.Participant.mark, participant.host.Host.mark, bind_tc_ok, hpw.host, stepOf]
          split <;> exact (spec_ok _).2 (And.intro rfl hp')
        all_goals simp only [Std.uncurry_apply_pair, bind_tc_ok, spec_ok]; exact And.intro rfl hp'
  · have hqn : UScalar.val i ≠ q.number := fun e => hi (UScalar.eq_of_val_eq (e.trans hp.number.symm))
    have eo : q.own (handle (i, r)) = none := if_neg hqn
    rw [eo] at hq
    have := Result.ok_injective hq; subst this
    simp only [if_neg hi, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Values.same_err]
    exact (spec_ok _).2 ⟨rfl, hp⟩

set_option maxHeartbeats 2000000 in
theorem disclose_answers (hs : Stands X p q) (h : signer.party.Run) (y)
    (hq : disclose (Parts.run X) q (handle h) = .ok y) :
    (haveI := X; Signer.disclose p h) ⦃ r => Answered X (fun m => bytes m.val) r y ⦄ := by
  have hp := hs.holds
  obtain ⟨i, r⟩ := h
  unfold Signer.disclose
  rw [signer_own, bind_tc_ok]
  unfold disclose at hq
  by_cases hi : i = p.number
  · have hqn : UScalar.val i = q.number := by rw [hi]; exact hp.number
    have eo : q.own (handle (i, r)) = some (Rel.num r) := if_pos hqn
    rw [eo] at hq
    simp only [map_eq_pure_bind] at hq
    obtain ⟨z, hz, hy⟩ := okKeeps_bind_eq hq
    have hy' := (Result.ok_injective hy).symm
    subst hy'
    simp only [if_pos hi, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (show_ref X (Ref.dutyFun (X := X)) hp.party r hs.waiting.le hz) fun w hw => ?_
    obtain ⟨sw, pw⟩ := w
    obtain ⟨hsw, hpw⟩ := hw
    obtain ⟨zs, zq⟩ := z
    dsimp only at hsw hpw
    cases sw with
    | Err e =>
      cases zs with
      | ok s => exact absurd hsw (by simp [ResIs])
      | error e' =>
        obtain rfl : Parts.endQ e = e' := hsw
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine spec_bind (residual_end e) fun v ⟨r, hr, he⟩ => (spec_ok _).2 ?_
        subst hr
        exact ⟨congrArg _ he, { hp with party := hpw }⟩
    | Ok st =>
      cases zs with
      | error e' => exact absurd hsw (by simp [ResIs])
      | ok s =>
        obtain rfl : bytes st.val = s := hsw
        simp only [Std.uncurry_apply_pair, bind_tc_ok, spec_ok]
        exact And.intro rfl { hp with party := hpw }
  · have hqn : UScalar.val i ≠ q.number := fun e => hi (UScalar.eq_of_val_eq (e.trans hp.number.symm))
    have eo : q.own (handle (i, r)) = none := if_neg hqn
    rw [eo] at hq
    have := Result.ok_injective hq; subst this
    simp only [if_neg hi, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Values.same_err]
    exact (spec_ok _).2 ⟨rfl, hp⟩
end Refine.MoulinMajorityFull.Calls
