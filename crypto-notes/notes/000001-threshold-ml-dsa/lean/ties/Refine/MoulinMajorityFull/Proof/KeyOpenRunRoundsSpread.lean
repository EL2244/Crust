import Refine.MoulinMajorityFull.Proof.CoordinatorOutWire
import Refine.MoulinMajorityFull.Proof.StreamHash
import Refine.MoulinMajorityFull.Proof.WireReaders
import Moulin.Proof.Chain.GateInst
open Common _root_.Rust MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.KeyOut
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Coordinator.Out
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G} {i j : Party G}

structure KQuorumFits (c : quorum.Quorum) (t : MoulinMajority.Task G) : Prop where
  (is : QuorumIs c t) (ok : G.Ok) (tok : t.Ok) (news : t.receiverList = []) (wide : System.Platform.numBits = 64)

theorem kfew (h : KQuorumFits c t) : t.partyList.length ≤ 128 := by
  have : (t.partyList.map G.point).toFinset ⊆ Finset.Icc 1 128 := fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact Finset.mem_Icc.2 (h.ok.1 j)
  have u := Finset.card_le_card this
  rwa [List.toFinset_card_of_nodup ((olds_nodup t).map_on fun _ a _ b => (h.ok.2 t.committee).1.injOn (h.tok.1 (mem_olds.1 a))
    (h.tok.1 (mem_olds.1 b))), List.length_map, Nat.card_Icc] at u
theorem ksmall (h : KQuorumFits c t) : Small t := by
  have := olds_length_ge h.ok h.tok
  have := kfew h
  have := Out.wide h.wide
  rw [Small, h.news, List.append_nil]; omega

variable [X : MoulinMajority.Rust.Ext]
theorem krows {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (h : KQuorumFits c t) {form : wire.Vector} {b g} (e : VecIs form (b, g))
    (g0 : g ≠ 0) (hg : g < 2 ^ 22) (y : Slice U8) {vs : List (ZMod m)}
    (read : wire.read_into I y (alloc.vec.Vec.new F) ⦃ r => Goods L r.val ∧ r.val.map L.val = vs ⦄) (gs : groupsN vs.length t.f = g)
    {w : Party G → Vals} (hw : ∀ j (a : j < t.partyList.length), ∀ k < g, ((symbolsL vs (numL (t.partyList.map G.point)) t.f).getD (j * g + k) 0).val =
      if b then (w t.partyList[j] k).2.val else (w t.partyList[j] k).1.val) :
    wire.rows I c form y ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = t.partyList.flatMap fun j => MoulinMajority.pack [(b, g)] (w j) ⦄ := by
  have big := Out.wide h.wide
  have le := kfew h
  have f1 := olds_length_ge h.ok h.tok
  have ol := old_length h.is
  have hf := h.is.f
  have ng : t.partyList.length * g ≤ 128 * 2 ^ 22 := Nat.mul_le_mul le hg.le
  obtain ⟨s1, s3, s2⟩ := sane h.wide (.inl ⟨_, e⟩) (e.1 ▸ hg)
  have cb : form.count.val * form.bits.val ≤ 2 ^ 22 * 64 := Nat.mul_le_mul (e.1 ▸ hg.le) s1
  unfold wire.rows
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    uncurry_apply_pair]
  step with read as ⟨v, gv, ev⟩
  have vl : v.val.length = vs.length := by rw [← ev, List.length_map]
  step with points_symbols_spec L v.deref c.old.deref c.f (by simpa using gv) (by omega) (by simp only [Plan.deref_val, ol, vl, hf, gs]; omega)
    as ⟨R, gR, eR⟩
  simp only [Plan.deref_val, ev, h.is.old, hf] at eR
  have Rl : (alloc.vec.Vec.val R).length = t.partyList.length * g := by
    have := congrArg List.length eR
    rwa [List.length_map, symbolsL_length, gs, numL, List.length_map, List.length_map] at this
  have c0 : (form.count != 0#usize) = true := by have := e.1; scalar_tac
  simp only [massert, c0, if_true, bind_tc_ok]
  step with Bits.len_spec form (by omega) as ⟨z, ez⟩
  have : c.old.len.val * z.val ≤ 128 * 2 ^ 30 := Nat.mul_le_mul (by simp; omega) (by omega)
  step as ⟨z2, _⟩
  unfold wire.rows_loop
  have cg : form.count.val = g := e.1
  refine loop.spec_decr_nat (fun x => t.partyList.length * g - x.2.val) (fun x => ∃ j ≤ t.partyList.length, x.2.val = j * g ∧
    bytes (alloc.vec.Vec.val x.1) = (t.partyList.take j).flatMap (fun j => MoulinMajority.pack [(b, g)] (w j)) ∧ (alloc.vec.Vec.val x.1).length ≤ j * 2 ^ 30)
    _ _ _ ?_ ⟨0, by simp, by simp, rfl, Nat.zero_le _⟩
  rintro ⟨out, a⟩ ⟨j, hj, a1, a2, a3⟩
  unfold wire.rows_loop.body
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
  dsimp only at a1 a2 a3
  split
  · rename_i lt
    have jl : j < t.partyList.length := by
      by_contra u
      have : t.partyList.length * g ≤ j * g := Nat.mul_le_mul_right _ (by omega)
      scalar_tac
    have : (j + 1) * g ≤ t.partyList.length * g := Nat.mul_le_mul_right _ jl
    rw [Nat.succ_mul] at this
    step as ⟨i5, e5⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨z, ez⟩
    step as ⟨s, es, ls⟩
    have res : Bits.residues L s.val = Bits.wordsOf b g (w t.partyList[j]) := by
      refine List.ext_getElem (by simp; scalar_tac) fun k k1 k2 => ?_
      have kg : k < g := by simpa using k2
      have := hw j jl k kg
      rw [← eR, List.getD_eq_getElem _ _ (by simp; omega)] at this
      simp only [Bits.residues, Bits.wordsOf, List.getElem_map, List.getElem_range, ← this, es, List.slice, List.getElem_take,
        List.getElem_drop, a1]
    step with Bits.vector_write_values_spec L form out s (fun x m => gR x (List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ m)))) s1
      (by scalar_tac) (fun x m => (Bits.wordsOf_lt x (res ▸ m)).trans_le (e.2.1 ▸ Bits.modulus_le _)) (by omega) (by omega) as ⟨o, eo⟩
    rw [res, e.2.1, ← Bits.pack_one] at eo
    refine ⟨⟨j + 1, jl, by rw [Nat.succ_mul]; omega, ?_, ?_⟩, by omega⟩
    · rw [eo, a2, List.take_add_one, List.getElem?_eq_getElem jl, List.flatMap_append]; simp
    · have := congrArg List.length eo
      rw [bytes_length, List.length_append, bytes_length, Byte.pack_length, Bits.size_one, ← cg, show width b = form.bits.val from e.2.1.symm] at this
      omega
  · have : j = t.partyList.length := by
      by_contra u
      have : (j + 1) * g ≤ t.partyList.length * g := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; scalar_tac
    exact (spec_ok _).2 (a2.trans (by rw [this, List.take_length]))
theorem kspread (h : KQuorumFits c t) {w x} (e : FieldIs t n kept fl (.batched w x)) (hx0 : x.2 ≠ 0) (hx22 : x.2 < 2 ^ 22) (y : Slice U8) {v} (hy : bytes y.val = MoulinMajority.pack [x] v) :
    fl.spread c y ⦃ r => bytes (show alloc.vec.Vec U8 from r).val =
      t.partyList.flatMap fun j => MoulinMajority.pack [(x.1, t.groups x.2)] (codeword t.f (MoulinMajority.unpack [x] (bytes y.val)) (G.point j)) ⦄ := by
  have big := Out.wide h.wide
  obtain ⟨b, m⟩ := x
  have m0 : m ≠ 0 := hx0
  have mlt : m < 2 ^ 22 := hx22
  have gl : t.groups m ≤ m ∧ t.groups m ≠ 0 := by
    unfold Task.groups Check.ceilDiv
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
    exact ⟨Nat.div_le_of_le_mul (by simp; nlinarith), (Nat.div_pos (by omega) (by omega)).ne'⟩
  have yl : y.val.length = Form.size [(b, m)] := by rw [← bytes_length, hy, Byte.pack_length]
  have ys : y.val.length ≤ 2 ^ 30 := by rw [yl, Bits.size_one]; unfold width; split_ifs <;> omega
  have cu : cut (span (b, m)) (MoulinMajority.unpack [(b, m)] (bytes y.val)) = MoulinMajority.unpack [(b, m)] (bytes y.val) := by
    rw [hy, Byte.unpack_pack]; funext k; cases b <;> simp [cut, span, Form.span] <;> omega
  unfold wire.Field.spread
  step with field_symbols_spec h.is (ksmall h) e as ⟨form, ef⟩
  refine spec_bind fpLaws.modulus fun p ep => ?_
  have md := ef.2.2
  cases b
  · rw [if_pos (UScalar.eq_of_val_eq (md.trans ep.symm))]
    refine krows fpLaws h ef gl.2 (gl.1.trans_lt mlt) y (vs := (List.range m).map fun i => (MoulinMajority.unpack [(false, m)] (bytes y.val) i).1)
      (spec_mono (Bits.into_p y yl _ (by omega) (by simp; omega)) fun r ⟨l, el, hl⟩ => ?_) (by simp [groupsN_eq_per, Task.groups]) fun j a k hk => ?_
    · obtain ⟨u1, u2⟩ := Bits.holdsP_iff.1 hl
      rw [show r.val = l from el]
      exact ⟨u1, u2.trans (by simp [Bits.wordsOf, Function.comp_def])⟩
    · have := symbolsL_fst (MoulinMajority.unpack [(false, m)] (bytes y.val)) (span (false, m)) t.f (t.partyList.map G.point) (j := j) (g := k) (by simpa using a)
        (by rwa [groupsN_eq_per])
      rw [cu, groupsN_eq_per, List.getD_eq_getElem (t.partyList.map _) _ (by simpa using a), List.getElem_map] at this
      exact congrArg ZMod.val this
  · rw [if_neg fun u => absurd (md.symm.trans ((congrArg UScalar.val u).trans ep)) (show q ≠ Moulin.P by decide)]
    refine krows fqLaws h ef gl.2 (gl.1.trans_lt mlt) y (vs := (List.range m).map fun i => (MoulinMajority.unpack [(true, m)] (bytes y.val) i).2)
      (spec_mono (Bits.into_q y yl _ (by omega) (by simp; omega)) fun r ⟨l, el, hl⟩ => ?_) (by simp [groupsN_eq_per, Task.groups]) fun j a k hk => ?_
    · obtain ⟨u1, u2⟩ := Bits.holdsQ_iff.1 hl
      rw [show r.val = l from el]
      exact ⟨u1, u2.trans (by simp [Bits.wordsOf, Function.comp_def])⟩
    · have := symbolsL_snd (MoulinMajority.unpack [(true, m)] (bytes y.val)) (span (true, m)) t.f (t.partyList.map G.point) (j := j) (g := k) (by simpa using a)
        (by rwa [groupsN_eq_per])
      rw [cu, groupsN_eq_per, List.getD_eq_getElem (t.partyList.map _) _ (by simpa using a), List.getElem_map] at this
      exact congrArg ZMod.val this
end Refine.MoulinMajorityFull.Coordinator.KeyOut
