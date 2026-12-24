import Refine.PingoHelped.Proof.Ahead.DeskBase
import Refine.PingoHelped.Proof.Ahead.PowersSend
/-! # Helpers ahead: the coordinator's steps of a block -/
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

variable (hw : Words64) (h : IsDesk B co H D)
include hw h

theorem reveal_spec {c y} (hc : IsSummed H c y) (ctx msg : Slice U8) : Coordinator.reveal co c ctx msg ⦃ r =>
    Res (fun a b => IsAsked H a.1 b.1 ∧ bytes a.2.val = b.2) r (H.asks D y (bytes ctx.val) (bytes msg.val)) ⦄ := by
  have f := h.facts; have big := hw.max; have := h.sizes.1.2.2.2.2.2.2.2.2.1
  unfold Coordinator.reveal Holder.asks
  rw [owns_eq h hc]
  by_cases k : y.pid = D.pid
  swap
  · simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    split <;> rfl
  simp only [if_pos k, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step with mu_spec' as ⟨o, ho⟩
  rw [h.group.1.names.2] at ho
  rw [← ho]
  rcases o with _ | mu
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some]
  obtain ⟨e1, e2, e3, e4, l0, l1, l2⟩ := id hc
  have a1 : c.padded.val.length = H.Z.attempts * 1920 := by rw [← bytes_length, e4, l2]
  have a2 : c.cms.val.length = 64 * Γ.row.active := by rw [← bytes_length, e3, l1]
  step with sum_spec (laws hw) co.pid c.b c.padded.deref (by simp [Short, a1]; omega) as ⟨sum, hsum⟩
  step with content_spec (laws hw) co.tr c.b mu c.cms.deref sum (by simp [Short, a2]; omega) as ⟨ct, hct⟩
  step with after_spec hw c.b c.cms.deref (by simp [a2]; omega) as ⟨o, o1, o2⟩
  step with extend_spec o c.padded.deref (by simp [a1, a2] at o2 ⊢; omega) as ⟨o', ho'⟩
  rw [deref_val, h.names.1, e2, e4] at hsum
  rw [deref_val, h.names.2.2.1, e2, e3, hsum] at hct
  exact ⟨⟨hc, rfl, hct, rfl, .none, .nil, by simp [bytes]; rfl, zero_is, .nil, by simp [bytes]; rfl, ⟨nofun, rfl⟩⟩,
    by rw [ho', bytes_append, o1, deref_val, deref_val, e2, e3, e4]⟩
omit hw h in
theorem many_flat {m : List Bytes} {n k : ℕ} (c : Counted m n k) : (many n (take k) m.flatten).run = some (.ok (m, [])) := by
  obtain ⟨rfl, c⟩ := c
  have key (l : List ℕ) (m : List Bytes) (e : l.length = m.length) (c : ∀ x ∈ m, x.length = k) :
      (l.mapM (fun _ => take k) m.flatten).run = some (.ok (m, [])) := by
    induction m generalizing l with
    | nil => obtain rfl := List.length_eq_zero_iff.1 e; rfl
    | cons a m ih =>
      obtain ⟨i, l, rfl⟩ := List.exists_cons_of_length_eq_add_one e
      have la := c a (.head _)
      rw [List.mapM_cons, run_bind, run_take, if_pos (by simp; omega), List.flatten_cons, List.take_left' la, List.drop_left' la]
      simp only [Option.bind_eq_bind, Option.bind_some, run_bind, ih l (by simpa using e) fun x hx => c x (.tail _ hx)]
      rfl
  exact key _ m (by simp) c

variable {s y} (hs : IsAsked H s y) (x : Slice (alloc.vec.Vec U8))
include hs
theorem revealed_did [glaze_helped.Ext] : Coordinator.revealed co s x ⦃ Did Same (IsAsked H) (H.revealed (owned x.val) D) y ⦄ := by
  have hi : names.SD.val = 48 := by simp [names.SD]
  have f := h.facts; have big := hw.max; have z6 := h.sizes.1.2.2.2.2.2.1
  have ow := owns_eq h hs.1
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := id hs
  unfold Holder.revealed
  refine opens_did h hs x _ _ _ (fun e => by simp only [Coordinator.revealed, ow, if_neg e, branch_err, bind_tc_ok, residual_err]) (fun e c => ?_) fun e c => ?_
  all_goals
    unfold Coordinator.revealed
    simp only [ow, if_pos e, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with lengths_spec as ⟨r, hr⟩
    rw [z6, hi] at hr
    subst hr
  · simp only [if_neg c, branch_err, bind_tc_ok, residual_err, spec_ok]
  have c' := (counted_iff ..).1 c
  simp only [if_pos c, branch_ok, bind_tc_ok]
  unfold Did
  have l := counted_flat c
  step with joined_spec x (by omega) as ⟨v, hv⟩
  step with reader_new_spec as ⟨r, _, l0⟩
  have rd := arrays_reads l0 48#usize co.z.signers
  rw [Reading, deref_val, hv, z6, show (48#usize).val = 48 from rfl, many_flat c] at rd
  refine spec_bind (show _ ⦃ _ ⦄ from rd) ?_
  rintro ⟨_ | _, _⟩ ⟨-, q⟩ <;> try exact q.elim
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with after_spec hw s.block.b v.deref (by rw [deref_val, ← bytes_length, hv]; omega) as ⟨o, o1, _⟩
  exact ⟨show bytes o.val = _ by rw [o1, deref_val, hv, b2], hs.1, a1, a2, q.1.1, a4, a5, a6, a7, a8, a9, a10⟩
theorem coined_did : Coordinator.coined co s x ⦃ Did Same (IsAsked H) (H.coined (owned x.val) D) y ⦄ := by
  have f := h.facts; have big := hw.max; have z6 := h.sizes.1.2.2.2.2.2.1
  have ow := owns_eq h hs.1
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := id hs
  unfold Holder.coined
  refine opens_did h hs x _ _ _ (fun e => by simp only [Coordinator.coined, ow, if_neg e, branch_err, bind_tc_ok, residual_err]) (fun e c => ?_) fun e c => ?_
  all_goals
    unfold Coordinator.coined
    simp only [ow, if_pos e, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with lengths_spec as ⟨r, hr⟩
    rw [z6] at hr
    subst hr
  · simp only [if_neg c, branch_err, bind_tc_ok, residual_err, spec_ok]
  have c' := (counted_iff ..).1 c
  simp only [if_pos c, branch_ok, bind_tc_ok]
  unfold Did
  step with joined_spec x (by rw [counted_flat c]; omega) as ⟨v, hv⟩
  refine spec_bind (read_spec hw v.deref _ (by omega)) fun r hr => ?_
  rw [deref_val, hv, z6, get_flat c] at hr
  rw [Q.orFail_bind]
  rcases e : (owned x.val).mapM getF with _ | w <;> rw [e] at hr <;> rcases r with a | a <;> try exact hr.elim
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨hr, hs⟩
  obtain ⟨hr, lw⟩ := hr
  have la := hr.length
  simp only [branch_ok, bind_tc_ok]
  unfold Coordinator.coined_loop
  refine spec_bind (index_loop _ (fun k (u : field.Fe) => Is u (w.take k).sum) (fun u => Is u w.sum) _ _ _ (by simp) zero_is ?_ ?_) fun u hu => ?_
  · intro i it it' u hi e hu
    have hi : i.val < a.val.length := by simpa using hi
    simp only [Coordinator.coined_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨g, hg⟩
    step with add_is hu (holds_at hr hi hg) as ⟨k, hk⟩
    exact ⟨_, rfl, by rwa [List.sum_take_succ _ _ (by omega), ← getElem!_pos]⟩
  · intro it it' u e hu
    simp only [Coordinator.coined_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at hu⟩
  step with encode_is hu as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  step with after_spec hw s.block.b b.to_slice (by simp) as ⟨o, o1, _⟩
  exact ⟨show bytes o.val = _ by rw [o1, to_slice_val, hb, b2], hs.1, a1, a2, a3, a4, a5, a6, hu, a8, a9, a10⟩
theorem folded_did : Coordinator.folded co s x ⦃ Did AllSame (IsAsked H) (H.folded (owned x.val) D) y ⦄ := by
  have sz : 32#usize * fold.SECOND ⦃ i => i.val = 352 ⦄ := by
    have : fold.SECOND.val = 11 := by simp [fold.SECOND]
    step as ⟨i, hi⟩; scalar_tac
  have f := h.facts; have big := hw.max; have z6 := h.sizes.1.2.2.2.2.2.1
  have ow := owns_eq h hs.1
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := id hs
  unfold Holder.folded
  refine opens_did h hs x _ _ _ (fun e => by simp only [Coordinator.folded, ow, if_neg e, branch_err, bind_tc_ok, residual_err]) (fun e c => ?_) fun e c => ?_
  all_goals
    unfold Coordinator.folded
    simp only [ow, if_pos e, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with sz as ⟨i, hi⟩
    step with lengths_spec as ⟨r, hr⟩
    rw [z6, hi] at hr
    subst hr
  · simp only [if_neg c, branch_err, bind_tc_ok, residual_err, spec_ok]
  have c' := (counted_iff ..).1 c
  simp only [if_pos c, branch_ok, bind_tc_ok]
  unfold Did
  step with seconds_spec hw x as ⟨r, hr⟩
  rw [Q.lift_bind]
  rcases e : (owned x.val).mapM (getAll 11) with b | w <;> rw [e] at hr <;> rcases r with a | a <;> try exact hr.elim
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨hr, hs⟩
  simp only [branch_ok, bind_tc_ok]
  step with second_view_spec hw s.first a7 x (fun v m => by have := c'.2 v m; simp at this ⊢; omega) (by simp; omega) as ⟨vw, γ, g1, g2⟩
  step as ⟨n, hn⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (others_spec hw _ x c (by omega) (by omega) (by simp)) fun o ho => (spec_ok _).2 ?_
  rw [a6] at g1 g2
  exact ⟨show owned o.val = _ by rw [ho, to_slice_val, hn, b2], hs.1, a1, a2, a3, a4, a5, a6, a7, hr, g1, g2⟩
theorem proved_did : Coordinator.proved co s x ⦃ Did AllSame (IsAsked H) (H.proved (owned x.val) D) y ⦄ := by
  have sz := (sizes_spec hw h.row h.sizes.1).2.2.2.2.2.2.2.1
  have f := h.facts; have big := hw.max; have z6 := h.sizes.1.2.2.2.2.2.1
  have ow := owns_eq h hs.1
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := id hs
  unfold Holder.proved
  refine opens_did h hs x _ _ _ (fun e => by simp only [Coordinator.proved, ow, if_neg e, branch_err, bind_tc_ok, residual_err]) (fun e c => ?_) fun e c => ?_
  all_goals
    unfold Coordinator.proved
    simp only [ow, if_pos e, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with sz as ⟨i, hi, i16⟩
    step with lengths_spec as ⟨r, hr⟩
    rw [z6, hi] at hr
    subst hr
  · simp only [if_neg c, branch_err, bind_tc_ok, residual_err, spec_ok]
  have c' := (counted_iff ..).1 c
  simp only [if_pos c, branch_ok, bind_tc_ok]
  unfold Did
  rw [Q.orFail_bind]
  rcases e1 : s.call with _ | ⟨pk, cl, nm⟩ <;> rcases e2 : y.call with _ | w <;> rw [e1, e2] at a4 <;> cases a4
  · exact (spec_ok _).2 ⟨rfl, hs⟩
  rename_i a4
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id a4
  dsimp only at k3
  have ln : nm.val.length < 2 ^ 16 := by rw [← bytes_length, k3]; exact k7
  simp only [alloc.vec.Vec.clear, bind_tc_ok, Option.elim_some]
  refine spec_bind (read_proofs_walk hw h.row h.sizes.1 x (by simp; omega) (fun l => { y with call := some w, proofs := l })
    (fun p s => { s with proofs := s.proofs ++ [p] }) fun _ _ => rfl) ?_
  rintro ⟨r, v⟩ ⟨l, g1, g2, g3, g4⟩
  rw [Q.set_bind, Q.run_bind]
  erw [g3]
  rcases r with _ | e
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs.1, a1, a2, a3, .some a4, g1, a6, a7, a8, a9, a10⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have sh : ∀ v ∈ x.val, v.length < 2 ^ 56 := fun v m => by have := c'.2 v m; simp at this ⊢; omega
  have view : (if co.z.coin = true then (do let a2 ← first_view s.ct nm.deref x; ok (a2, s.view, s.weights)) else
      (do let (a2, v3) ← names.view s.ct nm.deref x; ok (s.first, a2, v3))) ⦃ r => let p := plainView y.ct w.2.2 (owned x.val)
        bytes r.1.val = (if H.Z.coin then firstView y.ct w.2.2 (owned x.val) else y.first) ∧ bytes r.2.1.val = (if H.Z.coin then y.view else p.1) ∧
        Holds r.2.2.val (if H.Z.coin then y.weights else p.2) ⦄ := by
    rw [h.sizes.1.1]
    cases H.Z.coin
    · simp only [Bool.false_eq_true, if_false]
      step with plain_view_spec hw s.ct nm.deref (by simp [Short]; omega) x sh as ⟨a, b, q1, q2⟩
      rw [deref_val, a2, k3] at q1 q2
      exact ⟨a6, q1, q2⟩
    · simp only [if_true]
      step with first_view_spec hw s.ct nm.deref (by simp [Short]; omega) x sh as ⟨a, q1⟩
      rw [deref_val, a2, k3] at q1
      exact ⟨q1, a9, a10⟩
  refine spec_bind view ?_
  rintro ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩
  simp only [uncurry_apply_pair]
  step with after_spec hw s.block.b nm.deref (by simp; omega) as ⟨o, o1, o2⟩
  refine spec_bind (others_spec hw _ x c (by omega) (by omega) (by simp at o2 ⊢; omega)) fun u hu => (spec_ok _).2 ?_
  refine ⟨by rw [deref_val, o1, deref_val, b2, k3] at hu; exact hu, ?_⟩
  show IsAsked H _ (if H.Z.coin = true then _ else _)
  dsimp only at q1 q2 q3
  cases hc : H.Z.coin <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at q1 q2 q3 ⊢ <;>
    exact ⟨hs.1, a1, a2, a3, .some a4, g1, q1, a7, a8, q2, q3⟩

end Refine.PingoHelped.Ahead
