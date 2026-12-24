import Refine.PingoHelped.Proof.Desk.BlocksBase
/-! # Reveal, opened and proved -/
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
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}

theorem bit_iff (V : U64) (i : Usize) (hi : i.val < 64) : (V >>> i) ⦃ w => ((w &&& 1#u64) = 1#u64 ↔ V.val.testBit i.val) ⦄ := by
  step as ⟨w, hw⟩
  rw [UScalar.eq_equiv, UScalar.val_and, hw, Nat.testBit, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]
theorem told_spec (hw : Words64) (head cells : Slice U8) (a : Bool) (mu : Digest) (h1 : head.length < 2 ^ 40) (h2 : cells.length < 2 ^ 40) :
    glaze_helped.coordinator.told head cells a mu ⦃ r => bytes r.val = bytes head.val ++ bytes cells.val ++ if a then [] else bytes mu.val ⦄ := by
  have m := hw.max
  have lm : mu.val.length = 64 := by simp
  unfold glaze_helped.coordinator.told
  step as ⟨o, ho⟩
  have lo : o.val.length = head.val.length := by rw [ho]
  simp only [Slice.length] at h1 h2
  step as ⟨o1, ho1⟩
  have lo1 : o1.val.length = head.val.length + cells.val.length := by rw [ho1, ho, List.length_append]
  cases a
  · simp only [lift, bind_tc_ok, Bool.false_eq_true, if_false]
    step with extend_spec o1 mu.to_slice (by rw [to_slice_val]; omega) as ⟨o2, ho2⟩
    simp [ho2, ho1, ho]
  · simp [ho1, ho]

variable (hw : Words64) (h : IsDesk co K D)
include hw h
theorem ask_spec {c y} (hc : IsSummed K c y) (V : U64) (mu : Digest) : Coordinator.ask co c V mu ⦃ s v =>
    let sum := sumName D.pid y.b y.padded
    IsAsked K s ⟨y, V.val, bytes mu.val, content D.tr y.b (bytes mu.val) V.val y.cms sum, [], none, .replicate 64 0⟩ ∧
    owned v.val = ofFn fun p => two y.b ++ le 8 V.val ++ y.cms ++ (if K.Active y.b p then y.padded else sum) ++
      if V.val.testBit (K.party p) then [] else bytes mu.val ⦄ := by
  have m := hw.max
  have := h.layout
  have := h.group.1.facts
  obtain ⟨lo, go⟩ := order_get h
  obtain ⟨e1, e2, e3, e4, l1, l2⟩ := hc
  have a1 : c.padded.val.length = K.size * 1920 := by rw [← bytes_length, e4, l2]
  have a2 : c.cms.val.length = 64 * Γ.row.active := by rw [← bytes_length, e3, l1]
  unfold Coordinator.ask
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift]
  step with sum_spec (laws hw) co.pid c.b (alloc.vec.Vec.deref c.padded) (by simp [Short, a1]; omega) as ⟨sum, hsum⟩
  rw [deref_val, h.names.1, e2, e4] at hsum
  step as ⟨a, ha⟩
  have la : a.val.length = 2 := by simp
  step as ⟨h0, hh0⟩
  step with extend_spec h0 (core.num.U64.to_le_bytes V).to_slice (by simp [hh0]; omega) as ⟨h1, hh1⟩
  step with extend_spec h1 (alloc.vec.Vec.deref c.cms) (by simp [hh1, hh0, a2]; omega) as ⟨h2, hh2⟩
  have eh : bytes h2.val = two y.b ++ le 8 V.val ++ y.cms := by
    rw [hh2, hh1, hh0, bytes_append, bytes_append, deref_val, to_slice_val, to_slice_val, ha, u64_to_le, e2, e3]
  have lh : h2.val.length < 2 ^ 40 := by simp [hh2, hh1, hh0, a2]; omega
  set z := ofFn fun p => two y.b ++ le 8 V.val ++ y.cms ++ (if K.Active y.b p then y.padded else sumName D.pid y.b y.padded) ++
      if V.val.testBit (K.party p) then [] else bytes mu.val with hz
  have lz : z.length = Γ.row.T := by simp [hz]
  unfold Coordinator.ask_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => owned v.val = z.take k) (fun v => owned v.val = z)
    _ _ _ (by simp) rfl ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hv
    have hi : i.val < Γ.row.T := by simpa [lo] using hi
    have vl : v.val.length = i.val := by simpa [owned, lz, hi.le] using congrArg List.length hv
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    have eu : u.val = K.party ⟨i.val, hi⟩ := by rw [hu]; exact go ⟨i.val, hi⟩ _
    have := h.group.1.party_lt ⟨i.val, hi⟩
    step with bit_iff V u (by omega) as ⟨w, hb⟩
    step with group_slot_spec h.group.1 c.b ⟨i.val, hi⟩ i rfl as ⟨o, ho, _⟩
    rw [e2] at ho
    have zi : z.take (i.val + 1) = z.take i.val ++ [two y.b ++ le 8 V.val ++ y.cms ++ (if K.Active y.b ⟨i.val, hi⟩ then y.padded else sumName D.pid y.b y.padded) ++
      if V.val.testBit (K.party ⟨i.val, hi⟩) then [] else bytes mu.val] := by
      rw [List.take_succ_eq_append_getElem (by omega)]; simp only [hz, List.getElem_ofFn]
    rcases o with _ | o
    swap
    · refine (if_pos rfl).symm ▸ ?_
      have k : K.Active y.b ⟨i.val, hi⟩ := ho.1 rfl
      step with told_spec hw h2.deref c.padded.deref _ mu (by simpa using lh) (by simp [a1]; omega) as ⟨t, ht⟩
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [zi, ← hv, hv1, if_pos k, ← eh, ← e4, ← eu]
      simp [owned, ht, hb]
    · refine (if_neg Bool.false_ne_true).symm ▸ ?_
      have k : ¬ K.Active y.b ⟨i.val, hi⟩ := fun a => by simpa using ho.2 a
      step with told_spec hw h2.deref sum.to_slice _ mu (by simpa using lh) (by simp) as ⟨t, ht⟩
      step as ⟨v1, hv1⟩
      refine ⟨_, rfl, ?_⟩
      rw [zi, ← hv, hv1, if_neg k, ← eh, ← hsum, ← eu]
      simp [owned, ht, hb]
  · intro it it' v e hv
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lz, lo])] at hv⟩
  step with own_content_spec hw co.tr mu sum c.b V (alloc.vec.Vec.deref c.cms) (by simp [Short, a2]; omega) as ⟨ct, hct⟩
  rw [deref_val, h.names.2.2, e2, e3, hsum] at hct
  exact ⟨⟨⟨e1, e2, e3, e4, l1, l2⟩, rfl, rfl, hct, rfl, rfl, by simp [bytes]; rfl, by simp⟩, hv⟩

theorem reveal_spec {c y} (hc : IsSummed K c y) (V : U64) (ctx msg : Slice U8) : Coordinator.reveal co c V ctx msg ⦃ r =>
    Res (fun a b => IsAsked K a.1 b.1 ∧ owned a.2.val = b.2) r (K.asks D y V.val (bytes ctx.val) (bytes msg.val)) ⦄ := by
  unfold Coordinator.reveal Signer.asks
  step with owns_spec h hc as ⟨r, hr⟩
  subst hr
  by_cases k : K.Owns D y
  swap
  · simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok, false_and]
    split <;> rfl
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, true_and]
  step with mu_spec' as ⟨o, ho⟩
  rw [h.group.1.names.2] at ho
  rw [← ho]
  rcases o with _ | mu
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some]
  step with signers_spec h as ⟨w, hs⟩
  step with approving_spec h.group.1 V w hs as ⟨b, hb⟩
  split
  · rename_i t
    rw [if_pos (hb.1 t)]
    step with ask_spec hw h hc V mu as ⟨s, h1, h2⟩
    exact ⟨h1, h2⟩
  · rename_i t
    rw [if_neg fun a => t (hb.2 a)]
    exact (spec_ok _).2 rfl

theorem opened_spec {s y} (hs : IsAsked K s y) : Coordinator.opened co s ⦃ r => (r = true ↔ K.Opened D y) ⦄ := by
  unfold Coordinator.opened Signer.Opened
  step with parties_spec h as ⟨v, hv⟩
  rw [hs.1.2.1] at hv
  have lv : v.val.length = Γ.row.active := by rw [← nats_length, hv, parties_length]
  have ls : s.sds.val.length = y.sds.length := by rw [← hs.2.2.2.2.1, List.length_map]
  step with owns_spec h hs.1 as ⟨r, hr⟩
  subst hr
  by_cases k : K.Owns D y.block
  swap
  · simp [k, core.result.Result.is_ok]
  by_cases l : y.sds.length = Γ.row.active
  swap
  · simp [k, l, core.result.Result.is_ok, ls, lv]
  simp only [k, l, if_true, core.result.Result.is_ok, bind_tc_ok, UScalar.eq_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, ls, lv, decide_true, true_and]
  step with cells_spec h hw hs l v hv as ⟨r, hr⟩
  rcases r with a | e <;> rcases e' : K.cellsOf D y with b | b <;> rw [e'] at hr <;> first | exact hr.elim | simp [Except.isOk, Except.toBool]

end Bk

end Refine.PingoHelped
