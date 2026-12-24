import Refine.PingoHelped.Proof.Ahead.DeskRoots
import Refine.PingoHelped.Proof.Ahead.DeskBlock
import Refine.PingoHelped.Proof.Ahead.DeskScored
import Refine.PingoHelped.Proof.Ahead.DeskAnswered
import Refine.PingoHelped.Proof.Ahead.DeskSums
import Refine.PingoHelped.Proof.Ahead.DeskOpened
/-! # Helpers ahead: all calls of the coordinator -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open glaze_helped.ahead.coordinator (Coordinator Committed Session)
variable {Γ : Family} {H : Holder Γ} {B : fold.Basis → Prop} {co : Coordinator} {D : Desk H.τ}

theorem opens (hw : Words64) : Opens IsBasis := by
  intro Γ H g set signers s y hg hz e hy Named zero
  have big := hw.max
  have form : (if s.coin = true then ok (true, 2#u8) else ok (false, 1#u8) : Result (Bool × U8)) = ok (s.coin, if s.coin then 2#u8 else 1#u8) := by
    cases s.coin <;> rfl
  have ev : (g.val.plan.forms &&& if s.coin then 2#u8 else 1#u8).val = g.val.plan.forms.val &&& if s.coin then 2 else 1 := by
    cases s.coin <;> simp [UScalar.val_and]
  unfold Coordinator.new
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, glaze_helped.rows.Plan.impl.forms, form, uncurry_apply_pair, lift, e]
  generalize (g.val.plan.forms &&& if s.coin = true then 2#u8 else 1#u8) = m at ev ⊢
  by_cases q : m = 0#u8
  · rw [if_pos q, spec_ok]
    exact (if_neg fun k : Named => k.1 (by rw [← ev, q]; rfl)).mpr rfl
  have n1 : g.val.plan.forms.val &&& (if s.coin then 2 else 1) ≠ 0 := fun k => q (UScalar.eq_of_val_eq (by rw [ev, k]; rfl))
  rw [if_neg q]
  refine spec_bind (fine_spec hw s) fun b hb => ?_
  rw [← hz] at hb
  cases b
  · rw [if_neg nofun, spec_ok]
    exact (if_neg fun k : Named => nomatch hb.2 k.2).mpr rfl
  have nm : Named := ⟨n1, hb.1 rfl⟩
  rw [if_pos rfl]
  rcases y with o | er
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok, if_pos nm]
  obtain ⟨y1, y2, y3⟩ := hy o rfl
  have := hg.signers_length; have := hg.facts
  have l1 : set.val.length = Γ.row.T := by rw [← nats_length, y2]; omega
  have l2 : signers.val.length ≤ Γ.row.active := by rw [← nats_length, y3]; omega
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (request_spec hw set signers (by simp; omega) (by simp; omega) s) fun r hr => ?_
  rw [y2, y3, ← hz] at hr
  simp only [Sizes.new, bind_tc_ok]
  step with basis_spec hw s.coin as ⟨B, hB⟩
  simp only [vec_clone, bind_tc_ok, spec_ok]
  have z0 : bytes (Array.repeat 64#usize 0#u8).val = zero := by simp [bytes]; rfl
  have named : H.K.named = true := hg.plan.1.2 (.inl fun k => n1 (by rw [k]; simp))
  exact ⟨nm, ⟨o, rfl⟩, ⟨⟨hg, named, y1, hr⟩, ⟨⟨by rw [hz], by rw [hz], by rw [hz], by rw [hz], hg.row.1.1.T, hg.row.1.1.active, nm.2⟩,
    fun k => hB (by rwa [hz] at k)⟩, ⟨z0, z0, z0, z0⟩, ⟨rfl, rfl, le_rfl, Nat.succ_pos _, fun _ _ => .none⟩,
    ⟨.nil, zero_is, ⟨nofun, rfl⟩, ⟨nofun, rfl⟩, rfl⟩, .inl rfl, Nat.zero_le _, fun k => absurd rfl k, fun k => absurd rfl k⟩, trivial, hr⟩

theorem coordinates : Coordinates := fun hw => ⟨IsBasis, spec_mono (basis_spec hw true) fun _ h => h rfl, opens hw, fun _ _ _ _ x h =>
  ⟨named_did hw h x, engines_did hw h x, rooted_did hw h x, tossed_did hw h x, echoed_did hw h x,
    fun b => ⟨commit_spec hw b, committed_spec hw h x b⟩, fun _ _ ctx msg hc => reveal_spec hw h hc ctx msg, fun _ _ hs =>
    ⟨revealed_did hw h hs x, proved_did hw h hs x, coined_did hw h hs x, folded_did hw h hs x, fun hp =>
      ⟨fun _ k h1 h2 => scored_did hw h (h.kept.2.2.2 hp).1 h1 h2 hs x k, fun O w ht => opened_did hw h hs x hp O w ht,
        fun _ _ hv => answered_did hw h hp hs x hv⟩⟩⟩⟩

end Refine.PingoHelped.Ahead
