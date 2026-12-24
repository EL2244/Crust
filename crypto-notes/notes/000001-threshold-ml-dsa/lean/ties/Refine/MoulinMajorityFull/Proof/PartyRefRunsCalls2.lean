import Refine.MoulinMajorityFull.Proof.PartyRefRunsCalls
open Rust
open moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical Aeneas.Std.WP
namespace RefRuns
variable (X : MoulinMajority.Rust.Ext)

set_option maxHeartbeats 2000000 in
theorem signer_step_ref (hf : DutyFun X) {p : Signer} {q : QS} (hp : SIs X p q) (h : signer.party.Run)
    (reply : link.Reply) (hn : p.participant.waiting.items.length ≤ Usize.max)
    {y : Shown × QS}
    (hq : q.step (Parts.run X) (handle h) (bytes reply.common.val.val) (bytes reply.private.val) reply.round.val = .ok y) :
    (haveI := X; Signer.step p h reply) ⦃ y' => nextShown y'.1 = y.1 ∧ SIs X y'.2 y.2 ⦄ := by
  unfold SIs at hp ⊢
  obtain ⟨i, r⟩ := h
  unfold Signer.step Signer.own
  unfold SignerQ.step SignerQ.own at hq
  simp only [handle] at hq
  by_cases hi : i = p.number
  · have hqn : UScalar.val i = q.number := by rw [hi]; exact hp.number
    simp only [hqn, if_true, map_eq_pure_bind] at hq
    obtain ⟨z, hz, hy⟩ := okKeeps_bind_eq hq
    have hy' := (Result.ok_injective hy).symm
    subst hy'
    simp only [hi, if_true, Std.uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (step_ref X hf hp.party r reply hn hz) fun w hw => ?_
    obtain ⟨sw, pw⟩ := w
    obtain ⟨hsw, hpw⟩ := hw
    obtain ⟨zs, zq⟩ := z
    dsimp only at hsw hpw
    cases sw with
    | Err e =>
      cases zs with
      | ok s => exact absurd hsw (by simp [ResIs])
      | error e' =>
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
        simp only [bind_assoc_eq]
        refine spec_bind (refcalls_from_end e) fun v _ => ?_
        simp only [bind_tc_ok, spec_ok]
        exact ⟨rfl, { hp with party := hpw }⟩
    | Ok st =>
      cases zs with
      | error e' => exact absurd hsw (by simp [ResIs])
      | ok s =>
        simp only [ResIs] at hsw
        cases st <;> cases s <;> simp only [StepIs] at hsw <;>
          first
          | exact hsw.elim
          | (simp only [Std.uncurry_apply_pair, bind_tc_ok, spec_ok]
             exact ⟨by simp [nextShown, SignerQ.stepShown, SignerQ.marking, msgOf, hsw], { hp with party := hpw }⟩)
          | (simp only [Std.uncurry_apply_pair, participant.Participant.mark, participant.host.Host.mark, bind_tc_ok, hpw.host, SignerQ.marking]
             split <;> exact (spec_ok _).2 ⟨by simp [nextShown, SignerQ.stepShown, hsw], { hp with party := hpw }⟩)
  · have hqn : UScalar.val i ≠ q.number := fun e => hi (UScalar.eq_of_val_eq (e.trans hp.number.symm))
    simp only [hqn, if_false] at hq
    have := Result.ok_injective hq; subst this
    simp only [hi, if_false, Std.uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      spec_ok]
    exact And.intro rfl hp

set_option maxHeartbeats 2000000 in
theorem signer_show_ref (hf : DutyFun X) {p : Signer} {q : QS} (hp : SIs X p q) (h : signer.party.Run)
    (hn : p.participant.waiting.items.length ≤ Usize.max)
    {y : Shown × QS} (hq : q.showRun (Parts.run X) (handle h) = .ok y) :
    (haveI := X; Signer.disclose p h) ⦃ y' => showShown y'.1 = y.1 ∧ SIs X y'.2 y.2 ⦄ := by
  unfold SIs at hp ⊢
  obtain ⟨i, r⟩ := h
  unfold Signer.disclose Signer.own
  unfold SignerQ.showRun SignerQ.own at hq
  simp only [handle] at hq
  by_cases hi : i = p.number
  · have hqn : UScalar.val i = q.number := by rw [hi]; exact hp.number
    simp only [hqn, if_true, map_eq_pure_bind] at hq
    obtain ⟨z, hz, hy⟩ := okKeeps_bind_eq hq
    have hy' := (Result.ok_injective hy).symm
    subst hy'
    simp only [hi, if_true, Std.uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (show_ref X hf hp.party r hn hz) fun w hw => ?_
    obtain ⟨sw, pw⟩ := w
    obtain ⟨hsw, hpw⟩ := hw
    obtain ⟨zs, zq⟩ := z
    dsimp only at hsw hpw
    cases sw with
    | Err e =>
      cases zs with
      | ok s => exact absurd hsw (by simp [ResIs])
      | error e' =>
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        simp only [bind_assoc_eq]
        refine spec_bind (refcalls_from_end e) fun v _ => ?_
        simp only [bind_tc_ok, spec_ok]
        exact ⟨rfl, { hp with party := hpw }⟩
    | Ok st =>
      cases zs with
      | error e' => exact absurd hsw (by simp [ResIs])
      | ok s =>
        simp only [ResIs] at hsw
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
        exact ⟨by simp [showShown, hsw], { hp with party := hpw }⟩
  · have hqn : UScalar.val i ≠ q.number := fun e => hi (UScalar.eq_of_val_eq (e.trans hp.number.symm))
    simp only [hqn, if_false] at hq
    have := Result.ok_injective hq; subst this
    simp only [hi, if_false, Std.uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
      spec_ok]
    exact And.intro rfl hp

end RefRuns
end Refine.MoulinMajorityFull
