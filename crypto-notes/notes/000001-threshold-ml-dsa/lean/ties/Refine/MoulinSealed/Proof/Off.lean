import Refine.MoulinSealed.Proof.Wrap
import Refine.MoulinSealed.Statement.Starts
/-! # The layer when it is off -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem whole_cut (y : Slice U8) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) y { «end» := y.len } = ok y :=
  cut_eq (inner := bytes y.val) (by simp [Cuts]) (by simp) (by simp)
theorem take_off {y : sealed.party.Layer} (h : y.on = false) (ch incoming) : sealed.party.Layer.take (X := R.X.ext) y ch incoming = ok (.Ok incoming.len, y, ch) := by
  unfold sealed.party.Layer.take; simp [h]
theorem send_off {y : sealed.party.Layer} (h : y.on = false) (ch last m) : sealed.party.Layer.send (X := R.X.ext) y ch last m = ok (m, y) := by
  unfold sealed.party.Layer.send; simp [h]
theorem wide_off (hw : System.Platform.numBits = 64) {y : sealed.party.Layer} (h : y.on = false) (ch) (inner : Slice U8) {seed : Array U8 64#usize}
    (e : seed.val = if ch.round.val = 23 ∧ (show Octets from y.secret).val.length = 64 then (show Octets from y.secret).val else List.replicate 64 0#u8) :
    sealed.party.Layer.wide_seed (X := R.X.ext) y ch inner ⦃ r => r =
      (seed, if ch.round.val = 23 ∧ (show Octets from y.secret).val.length = 64 then { y with secret := alloc.vec.Vec.new U8 } else y) ⦄ := by
  unfold sealed.party.Layer.wide_seed
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, h, Bool.false_eq_true, if_false]
  split_ifs at e with c
  · rw [if_pos (by scalar_tac), if_pos (by have := c.2; scalar_tac), if_pos c]
    rw [show core.mem.take _ y.secret = ok (y.secret, alloc.vec.Vec.new U8) by
      simp [core.mem.take, secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]]
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (parts_spec inner (by rw [Usize.max, Usize.numBits, UScalarTy.numBits, hw])) fun a ⟨p, q, ea, _⟩ => ?_
    step as ⟨_, _⟩
    step as ⟨_, _⟩
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨s, hs⟩
    · simpa [deref_val] using c.2.symm
    congr 1
    exact Aeneas.Std.Array.ext _ _ (by rw [e, hs, Array.from_slice_val _ _ (by simpa [deref_val] using c.2), deref_val])
  · rw [if_neg c]
    have z : Array.repeat 64#usize 0#u8 = seed := Aeneas.Std.Array.ext _ _ (by rw [e]; rfl)
    split_ifs with a b
    · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c
    all_goals exact (spec_ok _).2 (by rw [z])
theorem passes_through (hw : System.Platform.numBits = 64) : OffClaim R where
  made := by
    refine ⟨fun I p => ?_, fun p seed => ?_, fun p => ?_⟩
    · simp [sealed.party.Prepare.unsealed, sealed.party.Layer.new, empty_eq]
    on_goal 2 => simp [sealed.party.Reshare.unsealed, sealed.party.Layer.new, empty_eq]
    unfold sealed.party.KeyGen.unsealed sealed.party.Layer.off
    simp only [empty_eq, Std.lift, bind_tc_ok, secret_new, LawfulMonad.bind_assoc]
    exact spec_bind (to_vec' _ (fun _ => rfl) _) fun v e => (spec_ok _).2 ⟨rfl, rfl, by simpa using e⟩
  batch I s incoming h := by
    refine ⟨fun q f hq => ?_, by unfold sealed.party.Prepare.disclose; simp [h], fun ch m => by unfold sealed.party.Prepare.last; simp [h]⟩
    unfold sealed.party.Prepare.round
    simp only [core.mem.replace, f, not_false_eq_true, decide_true, alive, prepare.Prepare.channel, bind_tc_ok, uncurry_apply_pair, take_off h, core.result.Result.is_err, Bool.false_eq_true, if_false, go_on, whole_cut]
    erw [hq]
    rcases q with ⟨(m | ⟨_ | b, m⟩) | a, p⟩ <;>
      simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back, prepare.Prepare.impl.early, send_off h] <;> exact (spec_ok _).2 rfl
  key s incoming h := by
    unfold sealed.party.KeyGen.round sealed.party.KeyGen.confirm
    simp only [take_off h, bind_tc_ok, uncurry_apply_pair, go_on, whole_cut]
    refine ⟨trivial, fun seed q e hq => spec_bind (wide_off hw h _ _ e) ?_⟩
    rintro _ rfl
    have off : (if s.inner.ch.round.val = 23 ∧ (show Octets from s.layer.secret).val.length = 64 then { s.layer with secret := alloc.vec.Vec.new U8 } else s.layer).on = false := by
      split <;> exact h
    simp only [secret_deref, bind_tc_ok, uncurry_apply_pair, hq]
    rcases q with ⟨(m | ⟨b, m⟩) | a, p⟩ <;> simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back, send_off off] <;> exact (spec_ok _).2 rfl
  move s incoming h := by
    unfold sealed.party.Reshare.round sealed.party.Reshare.confirm
    simp only [take_off h, bind_tc_ok, uncurry_apply_pair, go_on, whole_cut]
    refine ⟨trivial, fun q hq => ?_⟩
    unfold reshare.Reshare.round at hq
    obtain ⟨q', e, hq⟩ := of_bind hq
    simp only [e]
    rcases q' with ⟨(m | ⟨_ | b, m⟩) | a, p⟩ <;>
      simp only [reshare.leaves, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, empty_eq] at hq <;> cases Result.ok_injective hq <;>
      simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back, send_off h, empty_eq] <;> exact (spec_ok _).2 rfl
  erases p incoming := by
    unfold reshare.Reshare.round
    refine congrArg _ (funext fun ⟨r, s⟩ => ?_)
    rcases r with (m | ⟨_ | b, m⟩) | a <;>
      simp only [reshare.leaves, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, empty_eq]
end Refine.MoulinSealed
