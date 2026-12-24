import Refine.PingoHelped.Proof.Desk.PoolsPoly
import Refine.Pingo.Proof.Locks.Views
/-! # Name, roots and toss at the coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session After)
open List (range finRange ofFn)
open glaze_helped.coordinator
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}

theorem request_short {g} (h : IsGroup g K) : (K.request K.blocks K.size).length < 2 ^ 16 := by
  have := h.facts; have := h.signers_length
  have a := input_length [] K.signers; have b := input_length [] K.active
  simp only [input, List.nil_append, List.length_nil] at a b
  simp only [Signer.request, request, List.length_append, two_length]; omega

theorem named_did (hw : Words64) (h : IsDesk co K D) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.named co x ⦃ Did Same (fun c D => IsDesk c K D ∧ c.group = co.group) (K.listed (owned x.val)) D ⦄ := by
  have := h.facts; have big := @usize_big
  have t : co.order.len.val = Γ.row.T := by simpa using h.order.1
  unfold Coordinator.named
  step with lengths_spec as ⟨r, hr⟩
  rw [t] at hr
  subst hr
  split
  · rename_i c
    have l : (owned x.val).flatten.length ≤ 17 * 32 :=
      (flatten_le fun v m => (c.2 v m).le).trans (Nat.mul_le_mul_right _ (by rw [c.1]; omega))
    simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with joined_spec x (by omega) as ⟨v, hv⟩
    have lr := request_short h.group.1
    rw [← h.group.2.2] at lr
    step with pool_spec (laws hw) co.group.val.kid co.request.deref v.deref (by simp at lr ⊢; omega)
      (by rw [← hv] at l; simp at l ⊢; omega) as ⟨a, ha⟩
    rw [Did, Signer.listed, Q.must_bind, if_pos c, Q.modify_bind, Q.run_pure]
    refine ⟨hv, ⟨h.group, h.layout, ⟨?_, h.names.2⟩, h.coins, h.relay⟩, rfl⟩
    rw [ha, deref_val, deref_val, hv, h.group.2.2, h.group.1.names.1]
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Signer.listed, Q.must_bind, if_neg c]) ⟨h, rfl⟩

theorem others_spec (x : Slice (alloc.vec.Vec U8)) (p : Usize) (h : (owned x.val).flatten.length ≤ Usize.max) :
    glaze_helped.coordinator.others x p ⦃ r => bytes r.val = ((owned x.val).eraseIdx p.val).flatten ⦄ := by
  unfold glaze_helped.coordinator.others others_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (((owned x.val).take k).eraseIdx p.val).flatten) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < x.val.length := by simpa using hi
    have t := owned_take x.val i.val hi
    have lt : ((owned x.val).take i.val).length = i.val := by simp; omega
    simp only [others_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have ne : i.val ≠ p.val := by scalar_tac
      have u : ((owned x.val).take (i.val + 1)).eraseIdx p.val = ((owned x.val).take i.val).eraseIdx p.val ++ [bytes x.val[i.val].val] := by
        rw [t]
        rcases Nat.lt_or_gt_of_ne ne with c | c
        · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by omega)]
        · rw [List.eraseIdx_append_of_lt_length (by omega)]
      step as ⟨v, hv⟩
      have l := (((List.eraseIdx_sublist _ p.val).trans (List.take_sublist (i.val + 1) (owned x.val))).flatten).length_le
      rw [u, List.flatten_append, ← ho, ← hv] at l
      step with extend_spec o v.deref (by simpa using l.trans h) as ⟨o', ho'⟩
      exact ⟨_, rfl, by rw [u, List.flatten_append, ← ho, ← hv, ho', bytes_append]; simp⟩
    · have q : p.val = i.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ho, t, List.eraseIdx_append_of_length_le (by omega), List.eraseIdx_of_length_le (by omega), q, lt]; simp
  · intro it it' o e ho
    simp only [others_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

theorem root_lengths_spec (hw : Words64) (h : IsDesk co K D) (x : Slice (alloc.vec.Vec U8)) (hx : x.length = Γ.row.T) :
    root_lengths co.group.val co.layout x ⦃ r => if ∀ p : Place Γ, (owned x.val)[p.val]!.length = K.rootsLength p then
      r = .Ok () ∧ ∀ v ∈ x.val, v.val.length < 2 ^ 30 else r = .Err .Malformed ⦄ := by
  unfold root_lengths root_lengths_loop
  refine span_scan stepsSize _ (fun k => ∀ p : Place Γ, p.val < k → (owned x.val)[p.val]!.length = K.rootsLength p ∧ K.rootsLength p < 2 ^ 30)
    _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e g
    have hi : i.val < x.val.length := by simpa using hi
    simp only [root_lengths_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    step with roots_len_spec h.group.1 hw co.layout h.layout.1 h.layout.2.2.1 ⟨i.val, hx ▸ hi⟩ i rfl as ⟨n, h1, h2⟩
    have o : (owned x.val)[i.val]!.length = v.val.length := by rw [owned_get _ _ hi, hv]; simp
    split <;> simp only [spec_ok]
    · refine .inr ⟨_, rfl, ?_⟩
      rw [if_neg fun q => by have := q ⟨i.val, hx ▸ hi⟩; dsimp only at this; scalar_tac]
    · refine .inl ⟨trivial, fun p hp => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with c | c
      · exact g p c
      · obtain rfl : p = ⟨i.val, hx ▸ hi⟩ := Fin.ext c
        dsimp only; scalar_tac
  · intro it it' e g
    simp only [root_lengths_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have g (p : Place Γ) := g p (by have := p.2; simp at hx ⊢; omega)
    refine ⟨_, rfl, ?_⟩
    rw [if_pos fun p => (g p).1]
    refine ⟨rfl, fun v m => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := g ⟨i, hx ▸ hi⟩
    rw [owned_get _ _ hi] at this
    simp at this; omega

theorem rooted_did (hw : Words64) (h : IsDesk co K D) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.rooted co x ⦃ Did AllSame (fun c D => IsDesk c K D ∧ c.group = co.group) (K.rooted (owned x.val)) D ⦄ := by
  have := h.facts; have big := hw.max
  have t : co.order.len.val = Γ.row.T := by simpa using h.order.1
  have lc : co.coins.masked.len.val = D.coins.length := by rw [← h.coins.2.1]; simp
  unfold Coordinator.rooted
  have cnt := h.count
  step with cnt as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (Did.err (by rw [Signer.rooted, Q.get_bind, Q.must_bind, if_neg (by scalar_tac)]) ⟨h, rfl⟩)
  have c1 : D.coins.length = K.blocks * K.size := by scalar_tac
  split
  · exact (spec_ok _).2 (Did.err (by
      rw [Signer.rooted, Q.get_bind, Q.must_bind, if_pos c1, Q.must_bind, if_neg fun q => by have := q.1; simp at this; scalar_tac]) ⟨h, rfl⟩)
  have c2 : x.length = Γ.row.T := by scalar_tac
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with root_lengths_spec hw h x c2 as ⟨r, hr⟩
  split at hr
  · rename_i c3
    obtain ⟨rfl, s⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    step with list_spec co.pid x (fun v m => (s v m).trans (by norm_num)) as ⟨a, ha⟩
    have l : (owned x.val).flatten.length ≤ 17 * 2 ^ 30 := (flatten_le (n := 2 ^ 30) fun v m => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m
      simpa using (s u hu).le).trans (Nat.mul_le_mul_right _ (by simp at c2 ⊢; omega))
    unfold Coordinator.rooted_loop
    refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) =>
      owned o.val = (range k).map fun p => ((owned x.val).eraseIdx p).flatten)
      (fun o : alloc.vec.Vec (alloc.vec.Vec U8) => owned o.val = (range Γ.row.T).map fun p => ((owned x.val).eraseIdx p).flatten)
      _ _ _ (by simp) rfl ?_ ?_) fun o ho => ?_
    · intro i it it' o hi e ho
      have lo : o.val.length = i.val := by simpa using congrArg List.length ho
      simp only [Coordinator.rooted_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with others_spec x i (by omega) as ⟨v, hv⟩
      step as ⟨o', ho'⟩
      exact ⟨_, rfl, by rw [ho', owned_snoc, ho, hv, List.range_succ, List.map_append]; rfl⟩
    · intro it it' o e ho
      simp only [Coordinator.rooted_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, t ▸ ho⟩
    · rw [spec_ok, Did, Signer.rooted, Q.get_bind, Q.must_bind, if_pos c1, Q.must_bind, if_pos ⟨by simpa using c2, c3⟩, Q.set_bind, Q.run_pure]
      refine ⟨ho, ⟨h.group, h.layout, ⟨h.names.1, ?_, h.names.2.2⟩, h.coins, h.relay⟩, rfl⟩
      rw [ha, h.names.1]
  · rename_i c3
    subst hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Signer.rooted, Q.get_bind, Q.must_bind, if_pos c1, Q.must_bind, if_neg fun q => c3 q.2]) ⟨h, rfl⟩

theorem first_points_spec (x : Slice (alloc.vec.Vec U8)) (n : Usize) (hn : n.val ≤ x.length) (hx : ∀ v ∈ x.val, v.val.length = 32) :
    first_points x n ⦃ r => Res (fun a y => Holds a.val y ∧ a.val.length = n.val) r (formed (((owned x.val).take n.val).mapM getF)) ⦄ := by
  have big := x.property
  unfold first_points first_points_loop
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec field.Fe) => o.val.length = k ∧ ∃ y, ((owned x.val).take k).mapM getF = some y ∧ Holds o.val y)
    _ _ _ _ ⟨rfl, [], rfl, by simp [Holds]⟩ ?_ ?_
  · rintro i it it' o - hi e ⟨lo, y, g1, g2⟩
    have hi' : i.val < x.val.length := by simp at hn; omega
    have t := owned_take x.val i.val hi'
    simp only [first_points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    step with reader_new_spec as ⟨r, _, l0⟩
    step with field_spec' l0 as ⟨z, r', hz⟩
    have lv : (bytes v.deref.val).length = 32 := by simpa [hv] using hx _ (List.getElem_mem hi')
    obtain ⟨-, ⟨a, w, -, k, rfl, h2, -⟩ | ⟨-, k, rfl, -⟩ | ⟨c, -⟩⟩ := hz.cases
    · rw [List.take_of_length_le lv.le, deref_val, hv] at k
      simp only [branch_ok, bind_tc_ok]
      step as ⟨o', ho'⟩
      exact .inl ⟨_, rfl, by simp [ho', lo], y ++ [w], by rw [t, List.mapM_append, g1]; simp [k], ho' ▸ g2.snoc h2⟩
    · rw [List.take_of_length_le lv.le, deref_val, hv] at k
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      have : ((owned x.val).take n.val).mapM getF = none := by
        rw [← List.take_append_drop (i.val + 1) ((owned x.val).take n.val), List.take_take, min_eq_left (by omega), t,
          List.mapM_append, List.mapM_append, g1]
        simp [k]
      rw [this]; rfl
    · omega
  · rintro it it' o e ⟨lo, y, g1, g2⟩
    simp only [first_points_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [show max (0#usize).val n.val = n.val by simp] at g1 lo
    rw [g1]; exact ⟨g2, lo⟩

theorem encode_loop (v : alloc.vec.Vec field.Fe) {n g} (h : Has v.val n g) (hn : n < 2 ^ 16) :
    Coordinator.tossed_loop ⟨0#usize, v.len⟩ v (alloc.vec.Vec.new U8) ⦃ r =>
      bytes r.val = (range n).flatMap (fun i => putF (g i)) ∧ r.val.length = 32 * n ⦄ := by
  have big := @usize_big
  have := h.1
  unfold Coordinator.tossed_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (range k).flatMap (fun i => putF (g i)) ∧ o.val.length = 32 * k)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Coordinator.tossed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨f, hf⟩
    have a := h.2 _ hi
    rw [← hf] at a
    step with encode_spec f a.1 as ⟨b, hb⟩
    simp only [lift, bind_tc_ok]
    step with extend_spec o b.to_slice (by simp; omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [ho', bytes_append, h1, List.range_succ, List.flatMap_append, to_slice_val, hb, a.2]; simp, by simp [ho', h2]; omega⟩
  · intro it it' o e ho
    simp only [Coordinator.tossed_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [this] using ho⟩

theorem tossed_did (hw : Words64) (h : IsDesk co K D) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.tossed co x ⦃ Did Same (fun c D => IsDesk c K D ∧ c.group = co.group) (Signer.tossed Γ (owned x.val)) D ⦄ := by
  have := h.facts; have big := @usize_big
  have t : co.order.len.val = Γ.row.T := by simpa using h.order.1
  have f := h.row.f
  unfold Coordinator.tossed
  step with lengths_spec as ⟨r, hr⟩
  rw [t] at hr
  subst hr
  split
  · rename_i c
    have c' := (counted_iff ..).1 c
    simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step as ⟨n, hn⟩
    rw [f] at hn
    step with first_points_spec x n (by simp; omega) c'.2 as ⟨r, hr⟩
    rw [hn] at hr
    rcases e : ((owned x.val).take (Γ.row.f + 1)).mapM getF with _ | y <;> rw [e] at hr <;> rcases r with a | a <;> try exact hr.elim
    · cases (show a = _ from hr)
      simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
      exact Did.err (by rw [Signer.tossed, Q.get_bind, Q.must_bind, if_pos c, Q.orFail_bind, e]; rfl) ⟨h, rfl⟩
    · obtain ⟨hr, la⟩ := hr
      have la : a.deref.length = Γ.row.f + 1 := by simpa using la
      simp only [branch_ok, bind_tc_ok]
      step with coefficients_spec a.deref (y[·]!) (by omega) ⟨rfl, fun i hi => by
        simpa using hr.get i (by simpa using hi)⟩ as ⟨all, hall⟩
      rw [la] at hall
      step with encode_loop all hall (by omega) as ⟨o, h1, h2⟩
      step with (hashes (laws hw) hw co.lst co.lst o.deref o.deref n n (by simp; omega) (by simp; omega)).2.2.1 co.coins
        (by have := h.coins.2.2; rw [← h.coins.2.1] at this; simp at this ⊢; omega) as ⟨w, hw'⟩
      rw [Did, Signer.tossed, Q.get_bind, Q.must_bind, if_pos c, Q.orFail_bind, e, Option.elim_some, Q.set_bind, Q.run_pure]
      refine ⟨h1, ⟨h.group, h.layout, ⟨h.names.1, h.names.2.1, ?_⟩, h.coins, h.relay⟩, rfl⟩
      rw [hw', deref_val, h1, h.names.2.1, h.coins.1, h.coins.2.1]
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Signer.tossed, Q.get_bind, Q.must_bind, if_neg c]) ⟨h, rfl⟩

end Refine.PingoHelped
