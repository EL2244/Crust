import Refine.PingoHelped.Proof.Dealt.DeskPools
import Refine.PingoHelped.Proof.Dealt.DeskScored
import Refine.PingoHelped.Proof.Desk.BlocksAsk
/-! # The calls of the coordinator on a block -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}
open Bk (out out_bind out_get out_set out_pure out_orFail must_pos must_neg)

theorem told_spec (hw : Words64) (head : Slice U8) (a : Bool) (mu : Digest) (h1 : head.length < 2 ^ 40) :
    told head a mu ⦃ r => bytes r.val = bytes head.val ++ if a then [] else bytes mu.val ⦄ := by
  have m := hw.max
  have lm : mu.val.length = 64 := by simp
  unfold told
  step as ⟨o, ho⟩
  have lo : o.val.length = head.val.length := by rw [ho]
  simp only [Slice.length] at h1
  cases a
  · simp only [lift, bind_tc_ok, Bool.false_eq_true, if_false]
    step with extend_spec o mu.to_slice (by rw [to_slice_val]; omega) as ⟨o2, ho2⟩
    simp [ho2, ho]
  · simp [ho]
theorem flat_loop (v : alloc.vec.Vec (Std.Array U8 48#usize)) (hv : v.val.length ≤ 25) (o : alloc.vec.Vec U8) (ho : o.val.length = 2) :
    Coordinator.revealed_loop ⟨0#usize, v.len⟩ v o ⦃ r => bytes r.val = bytes o.val ++ (v.val.map (bytes ·.val)).flatten ⦄ := by
  have big := @usize_big
  unfold Coordinator.revealed_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes o.val ++ ((v.val.take k).map (bytes ·.val)).flatten ∧
    r.val.length = 2 + 48 * k) _ _ _ _ (by simp) ⟨by simp, by simp [ho]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Coordinator.revealed_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    have la : a.to_slice.val.length = 48 := by simp
    step as ⟨r1, hr⟩
    refine ⟨_, rfl, ?_, by rw [hr, List.length_append, h2, la]; omega⟩
    rw [hr, bytes_append, h1, List.take_succ_eq_append_getElem hi, ← ha]
    simp
  · rintro it it' r e ⟨h1, -⟩
    simp only [Coordinator.revealed_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1⟩

theorem read_sds_spec (x : Slice (alloc.vec.Vec U8)) (c : Counted (owned x.val) 25 48) (v : alloc.vec.Vec (Std.Array U8 48#usize)) (hv : v.val = []) :
    read_sds x v ⦃ r o => r = .Ok () ∧ o.val.map (bytes ·.val) = owned x.val ⦄ := by
  have big := @usize_big
  have lx : x.val.length = 25 := by simpa using c.1
  unfold read_sds read_sds_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (Std.Array U8 48#usize)) => o.val.map (bytes ·.val) = (owned x.val).take k) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    have lo : o.val.length = i.val := by simpa [hi.le] using congrArg List.length ho
    simp only [read_sds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    step with reader_new_spec as ⟨r, _, l0⟩
    step with array_spec l0 48#usize as ⟨z, r', hz⟩
    have lu : (bytes u.deref.val).length = 48 := by simpa [hu] using c.get _ hi
    obtain ⟨-, ⟨a, w, -, k, rfl, h2, -⟩ | ⟨-, k, -⟩ | ⟨k, -⟩⟩ := hz.cases
    · simp only [branch_ok, bind_tc_ok]
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_of_length_le lu.le, deref_val, hu] at k
      rw [ho', List.map_append, ho, owned_take _ _ hi, List.map_singleton, h2, Option.some.inj k]
    · cases k
    · exact absurd lu.ge (by simpa using k)
  · intro it it' o e ho
    simp only [read_sds_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

variable (hw : Words64) (h : IsDesk co G D)
include hw h
theorem reveal_spec {c y} (hc : IsSummed G c y) (V : U64) (ctx msg : Slice U8) : Coordinator.reveal co c V ctx msg ⦃ r =>
    Res (fun a b => IsAsked G a.1 b.1 ∧ owned a.2.val = b.2) r (G.asks D y V.val (bytes ctx.val) (bytes msg.val)) ⦄ := by
  have m := hw.max
  have short := h.cells
  unfold Coordinator.reveal Group.asks
  rw [owns_eq h hc, bind_tc_ok]
  by_cases k : G.Owns D y
  swap
  · simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok, false_and]
    split <;> rfl
  simp only [k, if_true, branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, true_and, h.t, lift]
  rw [← bind_assoc]
  refine spec_bind (admits_spec h.group.1 V) fun b hb => ?_
  cases b
  · simp only [Bool.false_eq_true, if_false, spec_ok, show ¬ G.Admits V.val from fun a => by simpa using hb.2 a]
    split <;> rfl
  rw [if_pos rfl]
  step with mu_spec' as ⟨o, ho⟩
  rw [h.group.1.names.2] at ho
  rw [← ho]
  rcases o with _ | mu
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, if_pos (hb.1 rfl)]
  obtain ⟨e1, e2, e3, e4, l1, l2⟩ := hc
  have a1 : c.padded.val.length = G.cellsLength := by rw [← bytes_length, e4, l2]
  have a2 : c.cms.val.length = 64 * 25 := by rw [← bytes_length, e3, l1]
  step as ⟨a, ha⟩
  have la : a.val.length = 2 := by simp
  step as ⟨h0, hh0⟩
  step with extend_spec h0 (core.num.U64.to_le_bytes V).to_slice (by simp [hh0]; omega) as ⟨h1, hh1⟩
  step with extend_spec h1 c.cms.deref (by simp [hh1, hh0, a2]; omega) as ⟨h2, hh2⟩
  step with extend_spec h2 c.padded.deref (by simp [hh2, hh1, hh0, a1, a2]; omega) as ⟨h3, hh3⟩
  have eh : bytes h3.val = two y.b ++ le 8 V.val ++ y.cms ++ y.padded := by
    rw [hh3, hh2, hh1, hh0, bytes_append, bytes_append, bytes_append, deref_val, deref_val, to_slice_val, to_slice_val, ha, u64_to_le, e2, e3, e4]
  have lh : h3.val.length < 2 ^ 40 := by simp [hh3, hh2, hh1, hh0, a1, a2]; omega
  unfold Coordinator.reveal_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => owned v.val = (range k).map fun q =>
    bytes h3.val ++ if V.val.testBit q then [] else bytes mu.val) (fun v => owned v.val = (range 25).map fun q =>
    bytes h3.val ++ if V.val.testBit q then [] else bytes mu.val) _ _ _ (by simp) rfl ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hv
    have hi : i.val < 25 := hi
    have vl : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [Coordinator.reveal_loop.body, e, bind_tc_ok, lift]
    step with Bk.bit_iff V i (by omega) as ⟨w, hb⟩
    step with told_spec hw h3.deref _ mu (by simpa using lh) as ⟨t, ht⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by rw [hv1, owned_snoc, hv, List.range_succ, List.map_append, ht]; simp [hb]⟩
  · intro it it' v e hv
    simp only [Coordinator.reveal_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  step with sum_spec (laws hw) co.pid c.b c.padded.deref (by simp [Short, a1]; omega) as ⟨sum, hsum⟩
  rw [deref_val, h.names.1, e2, e4] at hsum
  step with own_content_spec hw co.linked mu sum c.b V c.cms.deref (by simp [Short, a2]) as ⟨ct, hct⟩
  rw [deref_val, h.names.2.2.2, e2, e3, hsum] at hct
  exact ⟨⟨⟨e1, e2, e3, e4, l1, l2⟩, rfl, hct, rfl, rfl, by simp [bytes]; rfl, by simp⟩, eh ▸ hv⟩

variable {s y} (hs : IsAsked G s y) (x : Slice (alloc.vec.Vec U8))
include hs
omit hw in
theorem revealed_did : Coordinator.revealed co s x ⦃ Did Same (IsAsked G) (G.revealed (owned x.val) D) y ⦄ := by
  show Coordinator.revealed co s x ⦃ r => Res Same r.1 (out (G.revealed (owned x.val) D) y).1 ∧ IsAsked G r.2 (out (G.revealed (owned x.val) D) y).2 ⦄
  unfold Coordinator.revealed Group.revealed
  rw [out_bind, out_get, owns_eq h hs.1, bind_tc_ok]
  dsimp only
  by_cases k : G.Owns D y.block
  swap
  · rw [must_neg k]
    simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos k]
  simp only [k, if_true, branch_ok, bind_tc_ok, h.t]
  step with Dealt.lengths_spec as ⟨r, hr⟩
  rw [show names.SD.val = 48 by simp [names.SD]] at hr
  subst hr
  by_cases c : Counted (owned x.val) 25 48
  swap
  · rw [must_neg c]
    simp only [c, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, hs⟩
  rw [must_pos c, out_bind, out_set]
  simp only [c, if_true, branch_ok, bind_tc_ok, alloc.vec.Vec.clear]
  step with read_sds_spec x c (alloc.vec.Vec.new _) rfl as ⟨r, v, e, hv⟩
  subst e
  simp only [branch_ok, bind_tc_ok, lift]
  step as ⟨a, ha⟩
  step as ⟨o, ho⟩
  step with flat_loop v (by have := congrArg List.length hv; simp [c.1] at this; omega) o (by simp [ho]) as ⟨r, hr⟩
  exact ⟨show bytes r.val = two y.block.b ++ (owned x.val).flatten by rw [hr, hv, ho, to_slice_val, ha, hs.1.2.1], hs.1, hs.2.1, hs.2.2.1, hv, hs.2.2.2.2⟩

theorem proved_did : Coordinator.proved co s x ⦃ Did AllSame (IsAsked G) (G.proved (owned x.val) D) y ⦄ := by
  have mx := hw.max
  have nm := names' hw _ _ _ h.group.1 h.group.2
  unfold Coordinator.proved
  rw [owns_eq h hs.1, bind_tc_ok]
  by_cases k : G.Owns D y.block
  swap
  · simp only [k, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Group.proved, Q.get_bind, Q.must_bind, if_neg k]) hs
  simp only [k, if_true, branch_ok, bind_tc_ok, h.t, lift]
  have s6 := hs.2.2.2.2.1
  rcases e : s.call with _ | ⟨pick, call⟩ <;> rw [e] at s6
  · exact (spec_ok _).2 (Did.err (by rw [Group.proved, Q.get_bind, Q.must_bind, if_pos k, Q.orFail_bind, ← s6]; rfl) hs)
  have lc : call.val.length < 2 ^ 16 := by simpa using (hs.2.2.2.2.2.2 (pick, bytes call.val) s6.symm).2
  simp only [uncurry_apply_pair]
  unfold Coordinator.proved_loop
  refine spec_bind (index_loop _ (AllDeals (G.blockDeal D.pid y.block.b)) (fun r => r.1 = co ∧ AllDeals (G.blockDeal D.pid y.block.b) 25 r.2)
    _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [Coordinator.proved_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with (nm.2.2.2.2.2.2.2.1 co.pid s.block.b i hi).2.2 as ⟨d, hd⟩
    have := ho.1
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, ho.snoc (h.names.1 ▸ hs.1.2.1 ▸ hd) ho'⟩
  · intro it it' o e ho
    simp only [Coordinator.proved_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, ho⟩
  rintro ⟨c0, ds⟩ ⟨e0, hd⟩
  dsimp only at e0 hd
  subst c0
  simp only [uncurry_apply_pair]
  step as ⟨a, hnum⟩
  step as ⟨h0, hh0⟩
  step with extend_spec h0 call.deref (by simp [hh0]; omega) as ⟨h1, hh1⟩
  have eh : bytes h1.deref.val = two y.block.b ++ bytes call.val := by rw [deref_val, hh1, hh0, bytes_append, deref_val, to_slice_val, hnum, hs.1.2.1]
  step with nm.2.2.2.1 as ⟨n, hn⟩
  have top : Nat.clog 2 G.size ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h.group.2.2.2.2.1.le
  refine spec_bind (hand_runs hw x ds.deref _ (deref_val ds ▸ hd.1) (deref_val ds ▸ hd.2) n (by rw [hn, Group.proofLength]; omega) h1.deref (by simp [hh1, hh0]; omega)) ?_
  rintro r ⟨z, e', hr⟩
  rw [hn, eh] at e'
  rcases r with ⟨c, o⟩ | a <;> rcases z with b | z <;> first | exact hr.elim | skip
  · simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    have s0 : Short call.deref := by simp [Short]; omega
    step with (hashes' hw s.ct s.ct _ _ 0#usize c.deref s0 s0 (deref_val c ▸ hr.2.2)).2.2.2.2.2.1 as ⟨a, z', ha, _⟩
    rw [Did, Group.proved, Q.get_bind, Q.must_bind, if_pos k, Q.orFail_bind, ← s6, Option.map_some, Option.elim_some, ended_bind e']
    refine ⟨hr.2.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, rfl, ?_, fun c hc => hs.2.2.2.2.2.2 c (s6.symm.trans hc)⟩
    rw [ha, hs.2.2.1, deref_val, deref_val, hr.1]; rfl
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Group.proved, Q.get_bind, Q.must_bind, if_pos k, Q.orFail_bind, ← s6, Option.map_some, Option.elim_some, ended_bind e']) hs

end Refine.PingoHelped.Dealt
