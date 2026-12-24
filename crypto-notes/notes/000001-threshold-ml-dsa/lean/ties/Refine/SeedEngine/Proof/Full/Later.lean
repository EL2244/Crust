import Refine.SeedEngine.Proof.Full.First
/-! # Picks, ties in parts and open places in parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq word_of_val most_le getElem!_snoc getElem!_prefix)
open Build.Code (wiresOf pairs Forms.bind_eq Forms.take_loop Forms.take_mem Forms.empty_eq Forms.toVec_eq Forms.most_snoc Forms.ruled_eq
  Forms.wires_map Forms.wires_length Forms.all_none Forms.all_some Forms.ringNe_eq Forms.isOpen_eq Forms.formClone_eq Forms.multiplies_eq
  Forms.set_last Forms.kept_rule Forms.plan_ext shape_loop0_eq head_linear head_product mod32 mod32_val shl_eq shr_eq bitAt bit_one_iff
  bit_zero_iff bitAt_zero word_wide)
open Build.Code (bits_need ready_need count_need)

theorem picks_eq [Mode] (h : Firm c n) (count ready : Usize) : Program.picks c count ready = ok (picks count ready c) := by
  unfold Program.picks
  rw [shown_eq' (by have := h.lens; omega), bind_tc_ok]; rfl
theorem pick_eq [Mode] (h : Firm c n) (l : Slice Wire) (y : Usize) (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length)
    (hy : y.val < c.plan.publics.val.length) : Program.pick c l y = ok (pick l.val y c) := by
  have hs := h.small
  have hr : (shown c.plan y.val).ready.val ≤ n := (h.publics _ (Forms.take_mem hy)).2
  have loop : Program.pick_loop ⟨0#usize, l.len⟩ c l (shown c.plan y.val).ready = ok (need c (∀ x ∈ l.val, IsBits c x (wire c x).count),
      word (max (shown c.plan y.val).ready.val (most (l.val.map fun x => (wire c x).ready.val)))) := by
    unfold Program.pick_loop
    have := Forms.take_loop l.val (fun (iter1, self1, ready1) => Program.pick_loop.body l iter1 self1 ready1)
      (fun t => (need c (∀ x ∈ t, IsBits c x (wire c x).count),
        word (max (shown c.plan y.val).ready.val (most (t.map fun x => (wire c x).ready.val))))) id l.len (by simp)
      (fun i it it' hi e => ?_) fun it it' s e => ?_
    · rwa [need_true _ (by simp), List.map_nil, Build.most_nil, Nat.max_zero, word_of_val] at this
    · have hm := hw _ (Forms.take_mem hi)
      have hb := ready_le h (l := l.val.take i.val) fun w hw' => hw w (List.mem_of_mem_take hw')
      simp only [Program.pick_loop.body, e, bind_tc_ok, unc, sidx l i hi, count_need _ hm, bits_need _ hm, here_need h _ hm, ready_need _ hm,
        larger_eq, word_val ((max_le hr hb).trans_lt (show n < 2 ^ 32 by omega)), List.map_append, List.map_singleton, Forms.most_snoc, max_assoc]
      congr 4
      refine need_congr _ ?_
      simp only [List.forall_mem_append, List.forall_mem_singleton, isBits_iff]
      tauto
    · simp only [Program.pick_loop.body, e, bind_tc_ok]; rfl
  unfold Program.pick
  simp only [readyPublic_at c y hy, bind_tc_ok, loop, unc, Build.need_plan, idx _ _ hy, wires_vec, node_need h, Build.newNode_eq,
    Build.slotOf_bit]
  rfl
theorem sliceEmpty_eq {T : Type} (l : Slice T) : core.slice.Slice.is_empty l = ok (decide (l.val = [])) := by
  refine eq_ok ?_
  step as ⟨b, hb⟩
  rw [Bool.eq_iff_iff]; simp_all
theorem tieParts_eq [Mode] (h : Firm c n) (l : Slice Wire) (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length) :
    Program.tie_parts c l = ok (tieParts l.val c) := by
  have l6 : c.plan.ties.val.length + 1 < 2 ^ 32 := by have := h.lens; omega
  have loop (p : Prop) : Program.tie_parts_loop ⟨0#usize, l.len⟩ (need c p) l = ok (need c (p ∧ ∀ w ∈ l.val,
      (wire c w).ring = (wire c l.val[0]!).ring ∧ ((wire c w).ring = .Residue ∨ (wire c w).ring = .Short))) := by
    unfold Program.tie_parts_loop
    have := Forms.take_loop l.val (fun (iter1, self1) => Program.tie_parts_loop.body l iter1 self1)
      (fun t => need c (p ∧ ∀ w ∈ t, (wire c w).ring = (wire c l.val[0]!).ring ∧ ((wire c w).ring = .Residue ∨ (wire c w).ring = .Short)))
      id l.len (by simp) (fun i it it' hi e => ?_) fun it it' s e => ?_
    · rwa [need_congr c (q := p) (by simp)] at this
    · have hm := hw _ (Forms.take_mem hi)
      have h0 : 0 < l.val.length := by omega
      have hz := hw _ (Forms.take_mem h0)
      simp only [Program.tie_parts_loop.body, e, bind_tc_ok, unc, sidx l i hi, sidx l 0#usize h0, show (0#usize).val = 0 from rfl,
        Build.need_plan, nodeAt c _ hm, nodeAt c _ hz, ringEq_eq, need_eq, need_need]
      congr 3
      refine need_congr _ ?_
      simp only [List.forall_mem_append, List.forall_mem_singleton, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      tauto
    · simp only [Program.tie_parts_loop.body, e, bind_tc_ok]; rfl
  unfold Program.tie_parts
  simp only [sliceEmpty_eq, bind_tc_ok, need_eq, loop, wires_vec, Build.need_plan, push_eq _ _ l6, last_eq _ _ l6]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [tieParts]

/-- The set of some slots. -/
def slotSet (l : List Usize) : U32 := l.foldl (fun U (s : Usize) => U ||| Build.set (2 ^ s.val)) 0#u32
theorem slotSet_snoc (l : List Usize) (s : Usize) : slotSet (l ++ [s]) = slotSet l ||| set (2 ^ s.val) := by simp [slotSet]
theorem pow_val {s : Usize} (h : s.val < 32) : (set (2 ^ s.val)).val = 2 ^ s.val := Build.set_val (Nat.pow_lt_pow_right (by norm_num) h)
theorem slotSet_bit {l : List Usize} (h : ∀ s ∈ l, s.val < 32) (i : ℕ) : (slotSet l).val.testBit i ↔ ∃ s ∈ l, s.val = i := by
  induction l using List.reverseRecOn with
  | nil => simp [slotSet]
  | append_singleton l s ih =>
    rw [slotSet_snoc, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, ih fun x hx => h x (by simp [hx]), pow_val (h s (by simp)),
      Nat.testBit_two_pow]
    simp [or_and_right, exists_or]
theorem slotSet_one {l : List Usize} (h : ∀ s ∈ l, s.val < 32) (hl : l ≠ []) : slotSet l = 1#u32 ↔ ∀ s ∈ l, s.val = 0 := by
  rw [UScalar.eq_equiv, show (1#u32).val = 2 ^ 0 from rfl]
  constructor
  · intro e s hs
    have := (slotSet_bit h s.val).2 ⟨s, hs, rfl⟩
    rw [e, Nat.testBit_two_pow] at this
    exact (of_decide_eq_true this).symm
  · intro e
    refine Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ?_
    rw [slotSet_bit h, Nat.testBit_two_pow, decide_eq_true_eq]
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
    exact ⟨fun ⟨s, a, b⟩ => (e s a).symm.trans b, fun b => ⟨x, hx, (e x hx).trans b⟩⟩
theorem shl32 {s : Usize} (h : s.val < 32) : (1#u32 <<< s : Result U32) = ok (set (2 ^ s.val)) := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  refine Build.set_eq ?_
  rw [hx, Nat.one_shiftLeft, U32.size, U32.numBits]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
/-- The rules on the first wires of a place in parts. -/
def Apart (c : Program) (ring : Ring) (count : Usize) (t : List Wire) : Prop := (t ≠ [] → LaneRing ring) ∧ (t.map fun x => (wire c x).slot).Nodup ∧
  ∀ x ∈ t, (wire c x).ring = ring ∧ (wire c x).count = count ∧ (wire c x).sealed = false ∧ (c.follows ∨ (wire c x).slot.val = 0)
section
variable [M : Mode]
theorem parts_loop (h : Firm c n) (l : Slice Wire) (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length) (after : Usize)
    (hc : after.val < 2 ^ 32) (ring : Ring) (count : Usize) :
    Program.open_parts_loop ⟨0#usize, l.len⟩ c l 0#u32 after ring count (decide (LaneRing ring)) =
      ok (need c (Apart c ring count l.val), word (max after.val (most (l.val.map fun x => (wire c x).ready.val)))) := by
  have hs := h.small
  unfold Program.open_parts_loop
  have := Forms.take_loop l.val (fun (iter1, self1, used1, ready1) => Program.open_parts_loop.body l ring count (decide (LaneRing ring)) iter1 self1 used1 ready1)
    (fun t => (need c (Apart c ring count t), slotSet (t.map fun x => (wire c x).slot),
      word (max after.val (most (t.map fun x => (wire c x).ready.val))))) (fun s => (s.1, s.2.2)) l.len (by simp)
    (fun i it it' hi e => ?_) fun it it' s e => ?_
  · rwa [need_true _ (by simp [Apart]), List.map_nil, List.map_nil, Build.most_nil, Nat.max_zero, word_of_val] at this
  · have hm := hw _ (Forms.take_mem hi)
    have hb := ready_le h (l := l.val.take i.val) fun w hw' => hw w (List.mem_of_mem_take hw')
    have s1 : (wire c l.val[i.val]!).slot.val < 32 := (h.wire hm).2.2.2.1
    have s2 : ∀ s ∈ (l.val.take i.val).map fun x => (wire c x).slot, s.val < 32 := fun s hs => by
      obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hs
      exact (h.wire (hw w (List.mem_of_mem_take hw'))).2.2.2.1
    simp only [Program.open_parts_loop.body, e, bind_tc_ok, unc, sidx l i hi, Build.need_plan, nodeAt c _ hm, ringEq_eq, shr_eq _ _ s1, shl32 s1,
      lift, larger_eq, need_eq, need_need, word_val (max_lt hc (hb.trans_lt (show n < 2 ^ 32 by omega))), List.map_append,
      List.map_singleton, Forms.most_snoc, max_assoc, ← slotSet_snoc]
    congr 4
    refine need_congr _ ?_
    have s3 := slotSet_one (l := (l.val.take i.val).map (fun x => (wire c x).slot) ++ [(wire c l.val[i.val]!).slot])
      (by simpa only [List.forall_mem_append, List.forall_mem_singleton] using ⟨s2, s1⟩) (by simp)
    simp only [Apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_zero_iff, slotSet_bit s2, s3, List.map_append, List.map_singleton,
      List.forall_mem_append, List.forall_mem_singleton, List.nodup_append, List.nodup_singleton, Build.need_follows, List.forall_mem_map,
      Bool.not_eq_true, ← UScalar.eq_equiv, exists_eq_right, ne_eq, List.append_eq_nil_iff, List.cons_ne_nil, and_false, not_false_eq_true,
      forall_const, true_and]
    constructor
    · rintro ⟨⟨-, a2, a3⟩, ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩
      exact ⟨b5, ⟨a2, fun x hx q => b4 (List.mem_map.2 ⟨x, hx, q⟩)⟩, a3, b1, b2, b3, b6.imp_right And.right⟩
    · rintro ⟨a1, ⟨a2, a3⟩, a4, b1, b2, b3, b4⟩
      refine ⟨⟨fun _ => a1, a2, a4⟩, ⟨⟨⟨⟨b1, b2⟩, b3⟩, fun q => ?_⟩, a1⟩, ?_⟩
      · obtain ⟨x, hx, q⟩ := List.mem_map.1 q
        exact a3 x hx q
      · by_cases f : c.follows
        · exact .inl f
        · exact .inr ⟨fun x hx => (a4 x hx).2.2.2.resolve_left f, b4.resolve_left f⟩
  · simp only [Program.open_parts_loop.body, e, bind_tc_ok]; rfl
theorem openParts_any (W : Words64) (h : Firm c n) (l : Slice Wire) (U : U32) (after : Usize) (hl : l.val ≠ [])
    (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length) (hr : FormRing (wire c l.val[0]!).ring) (hc : after.val + 1 < 2 ^ 32) :
    Program.open_parts c l U after = ok (openParts l.val U after (need c (LaneRing (wire c l.val[0]!).ring))) := by
  have hs := h.small
  obtain ⟨-, l1, -, l3, -⟩ := h.lens
  replace l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  replace l3 : c.plan.lines.val.length + 1 < 2 ^ 32 := by omega
  have h0 : 0 < l.val.length := List.length_pos_iff.2 hl
  have hz := hw _ (Forms.take_mem h0)
  have s0 : (wire c l.val[0]!).slot.val < 32 := (h.wire hz).2.2.2.1
  have hb := ready_le h hw
  have m0 : (wire c l.val[0]!).ready.val ≤ most (l.val.map fun x => (wire c x).ready.val) :=
    Build.le_most (List.mem_map_of_mem (Forms.take_mem h0))
  have lin (w : Wire) : Form.impl.linear w = ok (lone (some w)) := by unfold Form.impl.linear lone; simp only [new_eq]
  have tail : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Wire) l { start := 1#usize } ⦃ s => s.val = l.val.tail ⦄ := by
    step as ⟨s, e⟩
    simp [e]
  obtain ⟨tl, et, htl⟩ := spec_imp_exists tail
  have hd : l.val.head? = some l.val[0]! := by
    obtain ⟨x, t, e⟩ := List.exists_cons_of_ne_nil hl
    simp [e]
  have fw : formWires (lone (some l.val[0]!)) = [(l.val[0]!).val] := by simp [formWires, lone]
  have hR := word_val (show max after.val (most (l.val.map fun x => (wire c x).ready.val)) < 2 ^ 32 by omega)
  have h' (p : Prop) : Firm { need c p with slot := (wire c l.val[0]!).slot, packs := false } n := { h.need p with slot := s0, extra := fun F e => { h.extra F e with } }
  unfold Program.open_parts
  simp only [sliceEmpty_eq, hl, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, sidx l 0#usize h0, show (0#usize).val = 0 from rfl,
    nodeAt c _ hz, count_at c _ hz]
  refine Forms.bind_eq (a := ((wire c l.val[0]!).ring, decide (LaneRing (wire c l.val[0]!).ring)))
    (by cases (wire c l.val[0]!).ring <;> simp [LaneRing]) ?_
  simp only [bind_tc_ok, nodeAt c _ hz, parts_loop h l hw after (by omega), unc,
    Build.need_plan, lin, Forms.ruled_eq rule_open_rows]
  refine Forms.bind_eq (opened_eq W (h' _) (f := lone (some l.val[0]!)) ⟨by rw [fw]; simp, by
    rw [Build.reads_none rfl, fw]; simpa using hz, by simp [lone]⟩ (by rw [head, fw]; exact hr) rfl (.inr nofun) U _ 1 (by rw [hR]; omega)) ?_
  simp only [opened, sends, sent, head, readyOf, fw, List.getElem!_cons_zero, List.map_cons, List.map_nil, Build.most_cons, Build.most_nil,
    Nat.max_zero, hR, Build.told_eq, addLine, addStep, addShown, bare, unc, Build.need_plan, last_eq _ _ l3, bind_tc_ok, et, wires_vec, htl,
    idxMut_last _ _ l1, idxMut_last _ _ l3, Bool.false_eq_true, false_and, and_false, if_false, openParts, addRow, hd]
  rw [max_eq_right (show (node c.plan (l.val[0]!).val).ready.val ≤ _ from m0.trans (le_max_right ..))]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  have pe : (lone (some l.val[0]!)).products.val = [] := Build.vec_nil
  simp only [Build.need_refused, Apart, Shaped, Panel, Lies, Here, fw, head, List.getElem!_cons_zero, List.forall_mem_singleton, word_of_val,
    Build.need_follows, wire, pe, if_false, ne_eq, hl, not_true_eq_false, not_false_eq_true, forall_const, true_and,
    or_true, Option.isSome_none, Bool.false_eq_true, false_or]
  have m := Forms.take_mem h0
  have nw : LaneRing (node c.plan (l.val[0]!).val).ring → ¬ Whole (node c.plan (l.val[0]!).val).ring := by
    rintro (e | e | e) <;> rw [e] <;> simp [Whole]
  refine and_congr_left fun _ => ⟨fun ⟨⟨a, b, d, e⟩, _, g, _⟩ => ⟨⟨a, b⟩, g, nw b, d, e⟩,
    fun ⟨⟨a, b⟩, g, b', d, e⟩ => ⟨⟨a, b, d, e⟩, (e _ m).2.2.1, g, ?_⟩⟩
  exact (e _ m).2.2.2.elim (fun x => .inr ⟨x, b'⟩) .inl
end
theorem openParts_eq (W : Words64) (h : Firm c n) (l : Slice Wire) (U : U32) (after : Usize) (hl : l.val ≠ [])
    (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length) (hc : after.val + 1 < 2 ^ 32) :
    Program.open_parts c l U after = ok (openParts l.val U after c) := by
  have hr : Served (wire c l.val[0]!).ring := (h.wire (hw _ (Forms.take_mem (List.length_pos_iff.2 hl)))).1.served
  rw [openParts_any W h l U after hl hw hr.form hc]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp only [openParts, addRow, Build.told_refused, Build.need_refused, Build.Code.need_wire]
  have : ¬ Whole (wire c l.val[0]!).ring → LaneRing (wire c l.val[0]!).ring := by
    rcases hr with (e | e | e | e) | e | e <;> rw [e] <;> simp [Whole, LaneRing]
  exact ⟨fun ⟨⟨⟨a, _⟩, b⟩, d⟩ => ⟨⟨a, b⟩, d⟩, fun ⟨⟨a, b⟩, d⟩ => ⟨⟨⟨a, this b.2.1⟩, b⟩, d⟩⟩

end Refine.SeedEngine.Batch.Full.Code
