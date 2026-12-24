import Refine.MoulinHelped.Proof.Committee.Small
import Refine.MoulinHelped.Statement.Coordinator
import Refine.MoulinHelped.Statement.Party
open Refine.Helped.Coordinator
/-! # A share or a committee of another protocol is refused -/
noncomputable section
namespace Refine.Helped.Own
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority Refine.Helped.Code
variable (X : Tables)
attribute [-simp] List.ofFn_succ

/-- A failed first test ends a start with Task. -/
theorem refused {β : Type} (k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) Unit → Result (core.result.Result β Abort))
    (hk : ∀ r, k (.Break r) = core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) r) :
    (do let r ← moulin_majority.require false .Task; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; k cf) ⦃ r => r = .Err .Task ⦄ := by
  have a : moulin_majority.require false .Task = ok (.Err .Task) := rfl
  have b : core.result.Result.Insts.CoreOpsTry.branch (.Err .Task : core.result.Result Unit Abort) = ok (.Break (.Err .Task)) := rfl
  simp [a, b, hk, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem keyGen_refuses : KeyGenRefuses X := fun c kem task seeds h => by
  unfold moulin_helped.keygen.KeyGen.start
  rw [ours_eq, bind_tc_ok, decide_eq_false h]
  exact refused _ fun _ => rfl
theorem reshare_refuses : ReshareRefuses X := by
  refine ⟨fun share c kem task seeds l h => ?_, fun shared c kem task seeds h => ?_⟩
  · unfold moulin_helped.reshare.Reshare.give
    refine spec_bind (whole_spec share l) fun b hb => spec_bind (Pₘ := (· = false)) ?_ fun b1 e => e ▸ refused _ fun _ => rfl
    split
    · rw [ours_eq, spec_ok]; exact decide_eq_false fun a => h ⟨hb.1 ‹_›, a⟩
    · exact (spec_ok _).2 rfl
  · unfold moulin_helped.reshare.Reshare.take
    rw [ours_eq, bind_tc_ok]
    refine spec_bind (Pₘ := (· = false)) ?_ fun b1 e => e ▸ refused _ fun _ => rfl
    split
    · rw [ours_eq, spec_ok]; exact decide_eq_false fun a => h ⟨of_decide_eq_true ‹_›, a⟩
    · exact (spec_ok _).2 rfl
theorem batch_refuses : BatchRefuses X := fun share task seed l h => by
  unfold moulin_helped.deposit.Prepare.start
  refine spec_bind (whole_spec share l) fun b hb => ?_
  obtain rfl : b = false := Bool.eq_false_iff.2 fun e => h (hb.1 e)
  exact refused _ fun _ => rfl
theorem keying_refuses : KeyingRefuses X := by
  refine ⟨fun c h => ?_, fun on set c h => ?_⟩
  · simp [moulin_helped.coordinator.Keying.keygen, ours_eq, h]
  · unfold moulin_helped.coordinator.Keying.reshare
    simp only [ours_eq, bind_tc_ok, decide_eq_true_eq]
    split_ifs with a b
    exacts [absurd ⟨a, b⟩ h, (spec_ok _).2 rfl, (spec_ok _).2 rfl]
theorem task_refuses : TaskRefuses X := fun on set signers attempts slots width h => by
  simp [moulin_helped.committee.batch, ours_eq, h]
end Refine.Helped.Own
