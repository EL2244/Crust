import Refine.MoulinSealed.Statement.Rest
import Refine.MoulinSealed.Proof.ChainTurns
import Refine.MoulinSealed.Proof.Layer
/-! # The small calls -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (R : Reading G)

theorem rest_claim (hw : System.Platform.numBits = 64) : RestClaim R where
  quiet i keys ch olds news y tags last incoming h e := by
    have w : Waits { y with on := true } none := ⟨rfl, by rw [show (show Octets from y.due).val = [] from e]; rfl⟩
    refine ⟨spec_mono (handed_spec h w tags) fun r u => u.1 (.inl rfl), ?_⟩
    unfold sealed.party.Layer.idle
    simp only [secret_deref, bind_tc_ok, is_empty_eq, decide_eq_true (w.empty.2 rfl), not_true_eq_false, decide_false, req_false, try_err, try_back, spec_ok]
  fresh := ⟨fun on => by simp [sealed.party.Layer.new, empty_eq], fun seed => by
    unfold sealed.party.Layer.off
    simp only [empty_eq, Std.lift, bind_tc_ok, secret_new]
    exact spec_bind (to_vec' _ (fun _ => rfl) _) fun v e => (spec_ok _).2 ⟨rfl, rfl⟩⟩
  lastOff P I s ms e := by
    simp only [sealed.chain.Preparing.open_last, e, Bool.false_eq_true, if_false]
    refine spec_bind (to_vec' _ (fun x => ?_) ms) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
    cases x <;> simp [core.option.Option.Insts.CoreCloneClone.clone, vec_clone]
  none x set c on a := by
    simp [sealed.chain.Keying.reshare, a, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  reads := ⟨fun _ => rfl, fun _ => rfl, fun _ I => ⟨fun _ => ⟨rfl, rfl⟩, fun s => ⟨group_eq I s.inner, channel_eq I s.inner⟩⟩⟩
end Refine.MoulinSealed
