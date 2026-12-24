import Refine.RimeWider.Proof.Sets.Words
/-! # The calls of sets.rs, and the tests and filters of lists.rs -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Finset (Icc)
open AllLive.Tie (slice_index)
open Sets

@[step] theorem count_ones_spec (s : U64) : core.num.U64.count_ones s ⦃ n => n.val = (setOf s.val).card ⦄ :=
  spec_mono (core.num.U64.count_ones_spec s) fun _ h => h.trans (card_setOf _).symm
@[step] theorem has_spec (s : U64) (i : U16) : sets.has s i ⦃ b => b = true ↔ i.val ∈ setOf s.val ⦄ := by
  unfold sets.has
  rw [mem_setOf]
  split_ifs with c1 c2
  · have c1 : i.val ≠ 0 := by simpa [UScalar.eq_equiv] using c1
    have c2 : i.val ≤ 64 := c2
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and]
    rw [hy, ← hj, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
    refine (iff_of_eq (congrArg (· = 1) (Nat.and_one_is_mod _))).trans ?_
    have : 1 ≤ i.val := by omega
    simp only [this, c2, true_and]
  · have c2 : ¬ i.val ≤ 64 := c2
    simp [c2]
  · have c1 : i.val = 0 := by simpa [UScalar.eq_equiv] using c1
    simp [c1]
@[step] theorem one_spec (i : U16) (h : 1 ≤ i.val ∧ i.val ≤ 64) : sets.one i ⦃ s => setOf s.val = {i.val} ⦄ := by
  unfold sets.one
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  have : 2 ^ (i.val - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [← setOf_bitset (S := {i.val}) (by simpa using h), hy, hj, Nat.shiftLeft_eq, U64.size, U64.numBits]
  simp only [UScalarTy.U64_numBits_eq, bitset, Finset.sum_singleton]
  rw [one_mul, Nat.mod_eq_of_lt this]
theorem Sets.next_signed (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it
    ⦃ (o : Option I32) (it' : core.ops.range.Range I32) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
@[step] theorem size_spec (s : U64) : sets.size s ⦃ n => n.val = (setOf s.val).card ⦄ := by
  have big := usize_big
  rw [card_setOf]
  unfold sets.size sets.size_loop
  refine loop.spec_decr_nat (fun x : core.ops.range.Range I32 × Usize => (64 - x.1.start.val).toNat)
    (fun x => x.1.end = 64#i32 ∧ ∃ k : ℕ, k ≤ 64 ∧ x.1.start.val = k ∧ x.2.val ≤ k ∧
      x.2.val = ((List.range k).filter s.val.testBit).length) _ _ _ ?_ ⟨rfl, 0, by omega, rfl, by simp, by simp⟩
  rintro ⟨it, c⟩ ⟨h1, k, hk, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (next_signed it)
  unfold sets.size_loop.body
  rw [h1] at e1 e2
  simp only [e, bind_tc_ok]
  split at e1
  · next hlt =>
    obtain ⟨rfl, e1⟩ := e1
    have hlt : it.start.val < 64 := hlt
    refine spec_bind (U64.ShiftRight_IScalar_spec s it.start (by omega) (by omega)) fun y hy => ?_
    have ey : y.val = s.val >>> k := by rw [hy.1, show IScalar.toNat it.start = k by simp [IScalar.toNat, h2]]
    have e4 : (y &&& 1#u64).val = s.val >>> k % 2 := by rw [UScalar.val_and, ey]; simp
    have e3 : (UScalar.cast .Usize (y &&& 1#u64)).val = s.val >>> k % 2 := by
      rw [UScalar.cast_val_eq, e4]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_self_pow (by
        have := System.Platform.numBits_pos; simp only [UScalarTy.numBits]; omega) 2))
    simp only [lift, bind_tc_ok]
    step as ⟨c', hc'⟩
    refine ⟨e2, ⟨k + 1, by omega, by simp [e1, h2], by omega, ?_⟩, by simp only [e1]; omega⟩
    rw [List.range_succ, List.filter_append, List.length_append, ← h4, hc', e3, List.filter_singleton,
      Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (s.val >>> k) with z | z <;> simp [z]
  · next hlt =>
    obtain ⟨rfl, -⟩ := e1
    have hlt : ¬ it.start.val < 64 := hlt
    obtain rfl : k = 64 := by omega
    exact (spec_ok _).2 h4
theorem Sets.below_one (n : ℕ) : (setOf n).filter (· < 1) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ h => by have := (mem_setOf.1 h).1; omega
@[step] theorem members_spec (s : U64) : sets.members s ⦃ v => nats v.val = members (setOf s.val) ⦄ := by
  have big := usize_big
  unfold sets.members sets.members_loop
  refine span_loop steps16 _ (fun k (v : alloc.vec.Vec U16) => nats v.val = members ((setOf s.val).filter (· < k))) _ _ _ _
    (by rw [show (1#u16).val = 1 from rfl, below_one]; simp [members, nats]) ?_ ?_
  · intro i it it' v _ _ e hv
    have l : v.val.length ≤ 64 := by
      rw [← nats_length, hv, members_length]; exact (Finset.card_filter_le _ _).trans (card_setOf_le _)
    unfold sets.members_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (has_spec s i) fun b hb => ?_
    rw [members_below, ← hv]
    split_ifs with c1 c2 c2
    · step as ⟨w, hw⟩
      exact .inl ⟨_, rfl, by simp [hw, nats]⟩
    · exact absurd (hb.1 c1) c2
    · exact absurd (hb.2 c2) c1
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by simp⟩)
  · intro it it' v e hv
    unfold sets.members_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hv.trans (congrArg _ (Finset.filter_true_of_mem fun j hj => ?_))⟩
    have := (mem_setOf.1 hj).1
    show j < 65
    omega
@[step] theorem place_spec (s : U64) (i : U16) : sets.place s i ⦃ n => n.val = ((setOf s.val).filter (· < i.val)).card ⦄ := by
  have big := usize_big
  unfold sets.place sets.place_loop
  refine span_loop steps16 _ (fun k (n : Usize) => n.val = ((setOf s.val).filter (· < k)).card) _ _ _ _
    (by rw [show (1#u16).val = 1 from rfl, below_one]; rfl) ?_ ?_
  · intro j it it' n _ _ e hn
    have l : n.val ≤ 64 := hn ▸ (Finset.card_filter_le _ _).trans (card_setOf_le _)
    unfold sets.place_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (has_spec s j) fun b hb => ?_
    rw [filter_succ]
    split_ifs with c1 c2 c2
    · step as ⟨w, hw⟩
      exact .inl ⟨_, rfl, by rw [Finset.card_insert_of_notMem (by simp), hw, hn]⟩
    · exact absurd (hb.1 c1) c2
    · exact absurd (hb.2 c2) c1
    · exact (spec_ok _).2 (.inl ⟨_, rfl, hn⟩)
  · intro it it' n e hn
    unfold sets.place_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hn.trans (congrArg _ (Finset.filter_congr fun j hj => ?_))⟩
    have := (mem_setOf.1 hj).1
    show j < max 1 i.val ↔ _
    omega
@[step] theorem quorum_spec (count n : U16) (s : U64) (i : U16) (h : n.val ≤ 64) : sets.quorum count n s i
    ⦃ b => b = true ↔ (setOf s.val).card = count.val ∧ setOf s.val ⊆ Icc 1 n.val ∧ i.val ∈ setOf s.val ⦄ := by
  have key : ((setOf s.val).filter (· < n.val + 1)).card = (setOf s.val).card ↔ setOf s.val ⊆ Icc 1 n.val := by
    rw [Finset.card_filter_eq_iff]
    refine ⟨fun k j hj => Finset.mem_Icc.2 ⟨(mem_setOf.1 hj).1.1, by have := k j hj; omega⟩, fun k j hj => ?_⟩
    have := Finset.mem_Icc.1 (k hj); omega
  unfold sets.quorum
  refine spec_bind (size_spec s) fun a ha => ?_
  simp only [lift, bind_tc_ok, UScalar.eq_equiv, core.convert.num.FromUsizeU16.from_val_eq, ha]
  split_ifs with c
  · step as ⟨m, hm⟩
    refine spec_bind (place_spec s m) fun b hb => ?_
    rw [hb, hm, ← c, ← key]
    split_ifs with d
    · exact spec_mono (has_spec s i) fun r hr => by rw [hr]; simp only [d, true_and]
    · simp only [d, false_and, and_false, spec_ok, Bool.false_eq_true]
  · simp [c]
theorem Sets.and_eq_iff (a g : U64) : a &&& g = g ↔ setOf g.val ⊆ setOf a.val :=
  ⟨fun h => Finset.inter_eq_right.1 (by rw [← setOf_and, h]), fun h => setOf_inj (by rw [setOf_and, Finset.inter_eq_right.2 h])⟩
theorem holding_spec (list : Slice U64) (g : U64) {l : List Parties} (h : IsSets list.val l) (hl : ∀ S ∈ l, S ⊆ Icc 1 64) :
    sets.holding list g ⦃ v => nats v.val = holding l (setOf g.val) ⦄ := by
  have e0 := isSets_length h
  unfold sets.holding sets.holding_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter (setOf g.val ⊆ l[·]!)) _ _ _ _
    (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < list.val.length := by simpa using hi
    have b : r.val.length ≤ i.val := by
      rw [← nats_length, hr]; exact (List.length_filter_le _ _).trans (by simp)
    have := list.property
    unfold sets.holding_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index list i hi) fun u hu => ?_
    have q := and_eq_iff u g
    rw [hu, (h.get hl (m := i.val) (by omega)).2, ← hu] at q
    rw [List.range_succ, List.filter_append, ← hr]
    split_ifs with c
    · step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using q.1 c)]; simp [hw, nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using mt q.2 c)]; simp⟩
  · intro it it' r e hr
    unfold sets.holding_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, holding, ← e0]; simp⟩
theorem quorums_spec (count n : U16) (list : Slice U64) (i : U16) (h : n.val ≤ 64) : lists.quorums count n list i ⦃ b => b = true ↔
    ∀ s ∈ list.val, (setOf s.val).card = count.val ∧ setOf s.val ⊆ Icc 1 n.val ∧ i.val ∈ setOf s.val ⦄ := by
  unfold lists.quorums lists.quorums_loop
  refine spec_mono (all_loop _ (fun a => (setOf (list.val[a]!).val).card = count.val ∧ setOf (list.val[a]!).val ⊆ Icc 1 n.val ∧
    i.val ∈ setOf (list.val[a]!).val) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro a it it' x _ ha e
    have ha : a.val < list.val.length := by simpa using ha
    simp only [lists.quorums_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index list a ha) fun u hu => spec_bind (quorum_spec count n u i h) fun b hb => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hb, hu]⟩
  · intro it it' x e
    simp only [lists.quorums_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hb, List.forall_mem_iff_getElem]
    simp only [true_and, Slice.len_val]
    exact ⟨fun k j hj => by have := k j (by simp) hj; rwa [getElem!_pos list.val j hj] at this,
      fun k j _ hj => by rw [getElem!_pos list.val j hj]; exact k j hj⟩
theorem with_spec (list : Slice U64) (i : U16) : lists.with list i ⦃ v => v.val = list.val.filter (i.val ∈ setOf ·.val) ⦄ := by
  unfold lists.with lists.with_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val = (list.val.take k).filter (i.val ∈ setOf ·.val)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro a it it' r ha e hr
    have ha : a.val < list.val.length := by simpa using ha
    have b : r.val.length ≤ a.val := by
      rw [hr]; exact (List.length_filter_le _ _).trans (by simp)
    have := list.property
    unfold lists.with_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index list a ha) fun u hu => spec_bind (has_spec u i) fun c hc => ?_
    rw [List.take_add_one, List.filter_append, ← hr, List.getElem?_eq_getElem ha, ← getElem!_pos list.val a.val ha, ← hu]
    split_ifs with d
    · refine spec_bind (slice_index list a ha) fun u' hu' => ?_
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw, hc.1 d, hu', ← hu]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [mt hc.2 d]⟩
  · intro it it' r e hr
    unfold lists.with_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr]; simp⟩
end Refine.RimeWider
