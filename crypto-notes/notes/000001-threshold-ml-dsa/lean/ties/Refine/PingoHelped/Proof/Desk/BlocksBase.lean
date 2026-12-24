import Refine.PingoHelped.Statement.Desk
import Refine.PingoHelped.Proof.Own
import Refine.Pingo.Proof.Locks.Views
import Refine.Pingo.Proof.Steps.Score
import Refine.Pingo.Proof.Bodies
/-! # Small facts for the calls on a block -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session)
open List (range finRange ofFn)
namespace Bk
variable {σ α β : Type}

/-- The value or refusal of a step, and the state that it leaves. -/
def out (x : Q σ β) (t : σ) : Except Abort β × σ := x.run.run t
theorem out_bind (x : Q σ α) (f : α → Q σ β) (t : σ) : out (x >>= f) t = match out x t with
    | (.ok a, t') => out (f a) t' | (.error e, t') => (.error e, t') := by
  show (x.run.run t |> fun p => (ExceptT.bindCont f p.1).run p.2) = _
  unfold out
  rcases x.run.run t with ⟨_ | _, _⟩ <;> rfl
theorem out_pure (a : β) (t : σ) : out (pure a) t = (.ok a, t) := rfl
theorem out_throw (e : Abort) (t : σ) : out (throw e : Q σ β) t = (.error e, t) := rfl
theorem out_get (t : σ) : out (get : Q σ σ) t = (.ok t, t) := rfl
theorem out_set (s t : σ) : out (set s : Q σ PUnit) t = (.ok ⟨⟩, s) := rfl
theorem out_modify (f : σ → σ) (t : σ) : out (modify f : Q σ PUnit) t = (.ok ⟨⟩, f t) := rfl
theorem out_must (c : Prop) (e) (t : σ) : out (must c e) t = (if c then .ok () else .error e, t) := by unfold must; split <;> rfl
theorem out_orFail (e) (x : Option β) (t : σ) : out (orFail e x) t = (x.elim (.error e) .ok, t) := by cases x <;> rfl
theorem out_lift (x : Except Abort β) (t : σ) : out (liftExcept x : Q σ β) t = (x, t) := by cases x <;> rfl
theorem must_pos {c : Prop} (h : c) (e) (f : Unit → Q σ β) (t : σ) : out (must c e >>= f) t = out (f ()) t := by
  rw [out_bind, out_must, if_pos h]
theorem must_neg {c : Prop} (h : ¬ c) (e) (f : Unit → Q σ β) (t : σ) : out (must c e >>= f) t = (.error e, t) := by
  rw [out_bind, out_must, if_neg h]
theorem did_iff {τ : Type} (R : α → β → Prop) (S : σ → τ → Prop) (x : Q τ β) (t r) : Did R S x t r ↔ Res R r.1 (out x t).1 ∧ S r.2 (out x t).2 := Iff.rfl

theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem owned_get (l : List (alloc.vec.Vec U8)) (i : ℕ) (h : i < l.length) : (owned l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ _ (by simpa [owned] using h)]; simp [owned]
theorem lengths_spec (x : Slice (alloc.vec.Vec U8)) (n len : Usize) : glaze_helped.coordinator.lengths x n len ⦃ r =>
    r = if Counted (owned x.val) n.val len.val then .Ok () else .Err .Malformed ⦄ := by
  unfold glaze_helped.coordinator.lengths glaze_helped.coordinator.lengths_loop
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ x.val.length = n.val ∧ ∀ i < k, (x.val[i]!).val.length = len.val)
    (fun b : Bool => b = true ↔ Counted (owned x.val) n.val len.val) _ _ _ (by simp) (by simp [UScalar.eq_equiv]) ?_ ?_) ?_
  · intro i it it' b hi e hb
    have hi : i.val < x.val.length := by simpa using hi
    simp only [glaze_helped.coordinator.lengths_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, hb, decide_eq_true_eq, UScalar.eq_equiv, alloc.vec.Vec.len_val, Nat.forall_lt_succ_right, and_assoc, hv]
    rw [getElem!_pos x.val i.val hi]
  · intro it it' b e hb
    simp only [glaze_helped.coordinator.lengths_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, hb.trans (and_congr (by rw [owned_length]) ?_)⟩
    simp only [owned, List.forall_mem_map, bytes_length, Slice.len_val, List.forall_mem_iff_getElem]
    exact forall₂_congr fun i hi => by rw [getElem!_pos x.val _ hi]
  · intro b hb
    cases b
    · simp [show ¬ Counted (owned x.val) n.val len.val from fun c => by simpa using hb.2 c]
    · simp [hb.1 rfl]

variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk} (h : IsDesk co K D)
include h
theorem owns_spec {c y} (hc : IsSummed K c y) : Coordinator.owns co c ⦃ r => r = if K.Owns D y then .Ok () else .Err .Refused ⦄ := by
  have e : c.pid = co.pid ↔ y.pid = D.pid := by
    rw [← hc.1, ← h.names.1, bytes_inj]; exact ⟨fun e => e ▸ rfl, fun e => Std.Array.ext _ _ e⟩
  have l : c.b < co.layout.blocks ↔ y.b < K.blocks := by rw [← hc.2.1, ← h.layout.1]; scalar_tac
  unfold Coordinator.owns Signer.Owns
  simp only [array_eq, bind_tc_ok, decide_eq_true_eq, e, l]
  split_ifs <;> simp_all
theorem order_get : co.order.val.length = Γ.row.T ∧ ∀ (p : Place Γ) (hp : p.val < co.order.val.length), co.order.val[p.val].val = K.party p :=
  get_of_map h.group.2.1
theorem actives_spec (b : Usize) : Coordinator.actives co b ⦃ v => nats v.val = ofFn fun a => (K.seat b.val a).val ⦄ := by
  unfold Coordinator.actives
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  exact group_actives_spec h.group.1 b
theorem parties_spec (b : Usize) : Coordinator.parties co b ⦃ v => nats v.val = K.parties b.val ⦄ := by
  unfold Coordinator.parties Coordinator.parties_loop
  step with actives_spec h as ⟨x, hx⟩
  obtain ⟨lx, gx⟩ := get_of_map hx
  obtain ⟨lo, go⟩ := order_get h
  have := h.group.1.facts
  have big := @usize_big
  have ly : (K.parties b.val).length = Γ.row.active := by simp [Signer.parties]
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (K.parties b.val).take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < Γ.row.active := by simpa [lx] using hi
    have vl : v.val.length = i.val := by simpa [ly, hi.le] using congrArg List.length hv
    simp only [Coordinator.parties_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have eu : u.val = (K.seat b.val ⟨i.val, hi⟩).val := by rw [hu]; exact gx ⟨i.val, hi⟩ _
    have := (K.seat b.val ⟨i.val, hi⟩).2
    step as ⟨y, hy⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv1, nats_append, hv, List.take_succ_eq_append_getElem (by omega)]
    have := go (K.seat b.val ⟨i.val, hi⟩) (by omega)
    simp only [nats, List.map_cons, List.map_nil, hy, Signer.parties, List.getElem_ofFn, ← this, eu]
  · intro it it' v e hv
    simp only [Coordinator.parties_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lx, ly])] at hv⟩
theorem signers_spec : glaze_helped.names.all (alloc.vec.Vec.deref co.order) ⦃ w => ∀ i, w.val.testBit i ↔ i ∈ K.signers ⦄ := by
  obtain ⟨lo, go⟩ := order_get h
  refine spec_mono (all_spec _ fun x hx => ?_) fun w hw i => ?_
  · rw [deref_val] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h.group.1.party_lt ⟨i, by omega⟩
    rw [← go ⟨i, by omega⟩ hi] at this; exact this.trans (by norm_num)
  · rw [hw, deref_val, h.group.2.1, mem_signers, List.mem_ofFn]
omit h in
theorem parties_length (b : ℕ) : (K.parties b).length = Γ.row.active := by simp [Signer.parties]
/-- open on the values of a session. -/
theorem cells_spec (hw : Words64) {s y} (hs : IsAsked K s y) (hl : y.sds.length = Γ.row.active) (v : alloc.vec.Vec Usize) (hv : nats v.val = K.parties y.block.b) :
    names.open co.pid s.block.b (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref s.block.cms) (alloc.vec.Vec.deref s.block.padded) (alloc.vec.Vec.deref s.sds) ⦃ r =>
      Res (fun a l => a.val.flatMap (nats ·.val) = l) r (K.cellsOf D y) ⦄ := by
  obtain ⟨⟨-, e2, e3, e4, l1, l2⟩, -, -, -, e5, -⟩ := hs
  have lv : v.val.length = Γ.row.active := by rw [← nats_length, hv, parties_length]
  have := h.layout
  have a1 : s.block.padded.val.length = K.size * 1920 := by rw [← bytes_length, e4, l2]
  have a2 : s.block.cms.val.length = 64 * Γ.row.active := by rw [← bytes_length, e3, l1]
  have a3 : s.sds.val.length = Γ.row.active := by rw [← hl, ← e5, List.length_map]
  have := open_spec (laws hw) hw co.pid s.block.b (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref s.block.cms) (alloc.vec.Vec.deref s.block.padded)
    (alloc.vec.Vec.deref s.sds) (by simp [a1]; omega) (by simp [lv, a3]) (by simp [lv, a2])
  simpa only [deref_val, h.names.1, e2, e3, e4, e5, hv, Signer.cellsOf] using this

end Bk

end Refine.PingoHelped
