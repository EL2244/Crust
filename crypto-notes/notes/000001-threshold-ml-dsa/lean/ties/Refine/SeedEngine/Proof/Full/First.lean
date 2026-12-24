import Refine.SeedEngine.Proof.Full.Forms
/-! # The calls that add one wire, place or tie -/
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
open Build (newNode ofSet givenPublic xor not withPublic sum tie factors cut zeros note sumOf concat claim knownBy)
open Build.Code (bits_need ready_need count_need multiple_eq count_eq cast_card card_word card_le div_eq max_eq' knownBy_eq
  Forms.and_assoc32)

theorem here_need [Mode] (h : Firm c n) (p : Prop) {w : Usize} (hw : w.val < c.plan.nodes.val.length) :
    Program.here (need c p) w = ok (need c (p ∧ Here c w)) := by
  rw [here_eq (c := need c p) w hw (h.wire hw).1, need_need]; rfl
/-- On bits the rule on slots is that of plain programs. -/
theorem isBits_iff (c : Program) (w : Wire) (k : Usize) : IsBits c w k ↔ (wire c w).ring = .Bit ∧ (wire c w).count = k ∧ Here c w := by
  unfold IsBits Build.Here Here
  refine and_congr_right fun e => ?_
  rw [e, Build.slotOf_bit, slotOf_bit]
theorem bit_node (hl : c.plan.nodes.val.length + 1 < 2 ^ 32) (count ready : Usize) (known : U32) (op : Op) :
    Program.node c .Bit count ready known op = ok (newNode .Bit count ready known op c) := by
  rw [node_eq (Served.wire (.inl (.inl rfl))) hl, Build.newNode_eq, Build.slotOf_bit, slotOf_bit]
theorem wires_vec (l : Slice Wire) : alloc.slice.Slice.to_vec Wire.Insts.CoreCloneClone l = ok (vec l.val) :=
  eq_ok (spec_mono (toVec_spec _ wireClone_eq l) fun _ e => vec_eq e)
variable [M : Mode]
theorem node_need (h : Firm c n) (p : Prop) (count ready : Usize) (known : U32) (op : Op) :
    Program.node (need c p) .Bit count ready known op = ok (newNode .Bit count ready known op (need c p)) :=
  bit_node (by have := h.lens.1; simp only [Build.need_plan]; omega) ..
theorem paired_eq (W : Words64) (h : Firm c n) (count : Usize) (hc : n + 2 * count.val + 4 < 2 ^ 31) :
    Program.paired c count = ok (paired count c) := by
  obtain ⟨-, -, -, -, l5, -⟩ := h.lens
  have hr : WireRing .Residue := Served.wire (.inl (.inr (.inl rfl)))
  have h' := h.apart (m := n + count.val + 1) (by omega) .Source (count := count) (slot := 0#usize) (copy := none) hr
    (by simp [room, Build.room]) (by omega) (by simp) (by simp)
  have e1 : (apart .Source .Residue count 0#usize none c).2.slot = c.slot := rfl
  have e2 : (apart .Source .Residue count 0#usize none c).2.plan.regions = snoc c.plan.regions _ := rfl
  unfold Program.paired paired
  rw [apart_eq W h _ hr _ _ _ (by omega), bind_tc_ok]
  simp only [unc, e1, e2, UScalar.eq_equiv (x := c.slot), last_eq _ _ (show c.plan.regions.val.length + 1 < _ by omega), bind_tc_ok]
  rw [apart_eq W h' _ hr _ _ _ (by omega), bind_tc_ok]
  split <;> rename_i e
  · rw [if_pos (by simpa using e)]
  · rw [if_neg (by simpa using e)]; rfl
theorem ofSet_eq (W : Words64) (h : Firm c n) (U : U32) (count ready : Usize) :
    Program.of_set c U count ready = ok (ofSet U count ready c) := by
  unfold Program.of_set
  rw [knows_eq W h.terms, bind_tc_ok, unc, node_need h]; rfl
theorem givenPublic_eq (h : Firm c n) (count ready : Usize) : Program.given_public c count ready = ok (givenPublic count ready c) := by
  obtain ⟨-, -, l3, -⟩ := h.lens
  unfold Program.given_public
  rw [shown_eq' (by omega)]; rfl
theorem xor_eq (h : Firm c n) {a b : Usize} (ha : a.val < c.plan.nodes.val.length) (hb : b.val < c.plan.nodes.val.length) :
    Program.xor c a b = ok (xor a b c) := by
  unfold Program.xor
  simp only [count_at c a ha, nodeAt c a ha, nodeAt c b hb, bind_tc_ok, lift, bits_eq a ha, bits_need _ hb, here_need h _ ha, here_need h _ hb,
    ready_need _ ha, ready_need _ hb, larger_eq, node_need h]
  rw [Build.xor, need_congr c (q := IsBits c a (wire c a).count ∧ IsBits c b (wire c a).count) (by simp only [isBits_iff]; tauto)]
theorem not_eq (h : Firm c n) {a : Usize} (ha : a.val < c.plan.nodes.val.length) : Program.not c a = ok (not a c) := by
  unfold Program.not
  simp only [count_at c a ha, Build.need_plan, nodeAt c a ha, bind_tc_ok, bits_eq a ha, here_need h _ ha, ready_need _ ha, count_need _ ha,
    node_need h]
  rw [Build.not, need_congr c (q := IsBits c a (wire c a).count) (by simp only [isBits_iff]; tauto)]
theorem withPublic_eq (h : Firm c n) {a p : Usize} (ha : a.val < c.plan.nodes.val.length) (hp : p.val < c.plan.publics.val.length) (op : Op) :
    Program.with_public c a p op = ok (withPublic a p op c) := by
  unfold Program.with_public
  simp only [idx _ _ hp, Build.need_plan, nodeAt c a ha, bind_tc_ok, bits_eq a ha, here_need h _ ha, ready_need _ ha, ringEq_eq, need_eq,
    need_need, readyPublic_at (need c _) p hp, larger_eq, node_need h]
  rw [withPublic, need_congr c (q := IsBits c a (shown c.plan p.val).count ∧ (shown c.plan p.val).ring = .Bit)
    (by simp only [isBits_iff, shown, decide_eq_true_eq]; tauto)]
  rfl
theorem sum_eq (h : Firm c n) (U : U32) (count round : Usize) : Program.sum c U count round = ok (sum U count round c) := by
  unfold Program.sum
  exact told_code h round _ .Residue count _ fun a u c => ok ((a, u), c)
theorem tie_eq (h : Firm c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) : Program.tie c w = ok (tie w c) := by
  obtain ⟨-, -, -, -, -, l6, -⟩ := h.lens
  have e : ∀ p, alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [w] p : Array Wire 1#usize)) = vec [w] := fun _ => vec_eq rfl
  unfold Program.tie
  simp only [nodeAt c w hw, bind_tc_ok, ringEq_eq, need_eq, lift, Build.need_plan, e,
    push_eq _ _ (show c.plan.ties.val.length + 1 < _ by omega), last_eq _ _ (show c.plan.ties.val.length + 1 < _ by omega)]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [tie, UScalar.eq_equiv (x := (wire c w).slot)]
theorem factors_eq (h : Firm c n) (count ready : Usize) : Program.factors c count ready = ok (factors count ready c) := by
  obtain ⟨-, -, -, -, -, -, -, l8, -⟩ := h.lens
  unfold Program.factors
  simp only [larger_eq, bind_tc_ok, push_eq _ _ (show c.plan.factors.val.length + 1 < _ by omega),
    last_eq _ _ (show c.plan.factors.val.length + 1 < _ by omega)]
  rfl
theorem cut_eq (W : Words64) (h : Firm c n) (U : U32) (count : Usize) (k : Cut) (round : Usize) (hc : count.val < 2 ^ 32) :
    Program.cut c U count k round = ok (cut U count k round c) := by
  obtain ⟨-, l2, l3, -⟩ := h.lens
  have e : (1#u32 <<< 13#i32 : Result U32) = ok 8192#u32 := by
    refine eq_ok ?_
    step as ⟨x, hx⟩
    exact UScalar.eq_of_val_eq (by rw [hx]; simp [U32.size, U32.numBits])
  have hg : (word (max k.group.val 1)).val = max k.group.val 1 := by
    rcases le_total k.group.val 1 with a | a
    · rw [max_eq_right a]; exact word_val (by norm_num)
    · rw [max_eq_left a, word_of_val]
  have hd : count.val / max k.group.val 1 ≤ count.val := Nat.div_le_self ..
  have hq : (word (count.val / max k.group.val 1)).val = count.val / max k.group.val 1 := word_val (by omega)
  have hk := card_le U
  unfold Program.cut
  simp only [multiple_eq, e, bind_tc_ok, need_eq]
  rw [step_eq' (by simp only [Build.need_plan]; omega) (by exact h.forced), bind_tc_ok]
  simp only [unc, larger_eq, bind_tc_ok, count_eq, lift, cast_card, show (1#usize).val = 1 from rfl]
  rw [div_eq _ _ (by rw [hg]; omega), bind_tc_ok, hg, mul_wide W _ _ (by rw [hq, card_word]; nlinarith), bind_tc_ok, hq, card_word,
    shown_eq' (by simp only [Build.addStep_publics, Build.need_plan]; omega), bind_tc_ok, unc,
    shown_eq' (by simp only [Build.addShown_publics, Build.addStep_publics, Build.need_plan]; rw [snoc_val _ (by omega)]; simp; omega),
    bind_tc_ok]
  simp only [unc, Build.addShown_steps, Build.addStep_steps, Build.addStep_fst, Build.need_plan,
    idxMut_last _ _ (show c.plan.steps.val.length + 1 < _ by omega), bind_tc_ok]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp [cut, bare, and_assoc]
theorem zeros_eq (h : Firm c n) (count : Usize) : Program.zeros c count = ok (zeros count c) := by
  unfold Program.zeros
  rw [bit_node (by have := h.lens.1; omega), max_eq']; rfl
theorem note_eq (h : Firm c n) (j count round : Usize) : Program.note c j count round = ok (note j count round c) := by
  unfold Program.note Program.noted
  simp only [need_eq, bind_tc_ok, mod32, shl_eq]
  rw [need_congr c (q := j.val < 32) (by simp)]
  exact told_code (h.need _) round _ .Residue count _ fun a u c => ok ((a, u), c)
theorem sourceInAll_eq (W : Words64) (h : Firm c n) (count : Usize) (hc : n + 16 * (4 * count.val + 1) < 2 ^ 31) :
    Program.source_in_all_slots c count = ok (sourceInAll count c) := by
  have hs : c.plan.terms.slots.val ≤ 16 := by have := h.terms; unfold Valid at this; omega
  have hr : WireRing .K := Served.wire (.inl (.inr (.inr (.inl rfl))))
  obtain ⟨-, -, -, -, l5, -⟩ := h.lens
  unfold Program.source_in_all_slots Program.everywhere Program.everywhere_loop
  refine eq_ok (index_loop _ (fun k (x : Program × alloc.vec.Vec Wire) =>
    let a := (List.range k).mapM (m := Makes)
      (fun s => apart .Source .K count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none)) c
    x.1 = a.2 ∧ x.2.val = a.1 ∧ a.1.length = k ∧ Firm a.2 (n + k * (4 * count.val + 1)) ∧ a.2.plan.terms = c.plan.terms ∧
      a.2.plan.regions.val.length = c.plan.regions.val.length + k) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl, by rw [show (0#usize).val = 0 from rfl, Nat.zero_mul]; exact h, rfl, rfl⟩ ?_ ?_)
  · rintro i it it' ⟨d, out⟩ hi e ⟨rfl, h2, h3, h4, h5, h6⟩
    dsimp only at h2
    generalize ha : (List.range i.val).mapM (m := Makes)
      (fun s => apart .Source .K count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none)) c = a at *
    have hm : (i.val + 1) * (4 * count.val + 1) ≤ 16 * (4 * count.val + 1) := Nat.mul_le_mul_right _ (by omega)
    have hw : (word c.plan.regions.val.length).val = c.plan.regions.val.length := word_val (by omega)
    have key : ∀ copy : Option Usize, (∀ j ∈ copy, j.val < a.2.plan.regions.val.length) →
        Firm (apart .Source .K count i copy a.2).2 (n + (i.val + 1) * (4 * count.val + 1)) := fun copy hcopy =>
      h4.apart (by omega) .Source hr (by simp only [room, Build.room, reduceCtorEq, if_false]; nlinarith) (by nlinarith) (by omega) hcopy
    simp only [Program.everywhere_loop.body, e, bind_tc_ok, unc, len_eq, apart_eq W h4 _ hr count _ _ (by omega),
      push_eq out _ (by rw [h2, h3]; omega), List.range_succ, Build.mapM_snoc, ha, word_of_val]
    have hl (copy) : (apart .Source .K count i copy a.2).2.plan.regions.val.length = a.2.plan.regions.val.length + 1 := by
      have := h4.lens.2.2.2.2.1
      show (snoc _ _).val.length = _
      rw [snoc_val _ (by omega)]; simp
    by_cases p : 0 < i.val
    · rw [if_pos (by simpa using p), if_pos p]
      refine of_eq rfl ⟨_, rfl, rfl, by rw [snoc_val _ (by rw [h2, h3]; omega), h2], by simp [h3], key _ ?_, h5, by rw [hl]; omega⟩
      rintro j ⟨⟩; omega
    · rw [if_neg (by simpa using p), if_neg p]
      exact of_eq rfl ⟨_, rfl, rfl, by rw [snoc_val _ (by rw [h2, h3]; omega), h2], by simp [h3], key _ (by simp), h5, by rw [hl]; omega⟩
  · rintro it it' ⟨d, out⟩ e ⟨rfl, h2, -⟩
    simp only [Program.everywhere_loop.body, e, bind_tc_ok, unc]
    exact of_eq rfl ⟨_, rfl, Prod.ext (vec_eq h2) rfl⟩
theorem low_eq (h : Firm c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) : Program.low c w = ok (Build.low w c) := by
  have e (p : Prop) (hp : p ↔ Build.Binary (wire c w).ring ∧ (wire c w).sealed = false) :
      (do let self2 ← Program.here (need c p) w
          let i ← Program.count self2 w
          let i1 ← Program.ready self2 w
          Program.node self2 .Bit i i1 0#u32 (.Low w)) = ok (Build.low w c) := by
    simp only [here_need h _ hw, count_need _ hw, ready_need _ hw, bind_tc_ok, node_need h]
    rw [Build.low, need_congr c (q := Build.Binary (wire c w).ring ∧ (wire c w).sealed = false ∧ Build.Here c w)
      (by rw [hp, and_assoc]; exact and_congr_right fun a => and_congr_right' (here_binary a))]
  unfold Program.low
  rw [nodeAt c w hw, bind_tc_ok]
  cases hr : (wire c w).ring <;> simp only [need_eq, bind_tc_ok] <;> exact e _ (by simp [hr, Build.Binary])
theorem sumOf_eq (h : Firm c n) (l : Slice Wire) (b : Bool) (hl : l.val ≠ []) (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length) :
    Program.sum_of c l b = ok (Build.sumOf l.val b c) := by
  have h0 : 0 < l.val.length := List.length_pos_iff.2 hl
  have hat : ∀ i < l.val.length, (l.val[i]!).val < c.plan.nodes.val.length := fun i hi => hw _ (Forms.take_mem hi)
  have hs := h.small
  have loop : Program.sum_of_loop ⟨0#usize, l.len⟩ c l (wire c l.val[0]!).count 0#usize core.num.U32.MAX =
      ok (need c (∀ x ∈ l.val, IsBits c x (wire c l.val[0]!).count), word (most (l.val.map fun x => (wire c x).ready.val)),
        l.val.foldl (fun k x => k &&& (wire c x).known) (set (2 ^ 32 - 1))) := by
    unfold Program.sum_of_loop
    refine eq_ok (index_loop _ (fun k (x : Program × Usize × U32) => x = (need c (∀ x ∈ l.val.take k, IsBits c x (wire c l.val[0]!).count),
      word (most ((l.val.take k).map fun x => (wire c x).ready.val)), (l.val.take k).foldl (fun k x => k &&& (wire c x).known) (set (2 ^ 32 - 1))))
      _ _ _ _ (by simp) ?_ ?_ ?_)
    · exact Prod.ext (need_true c (by simp)).symm (Prod.ext (word_eq rfl) max_eq')
    · rintro i it it' _ hi e rfl
      have hi : i.val < l.val.length := by simpa using hi
      have hm := ready_le h (l := l.val.take i.val) fun w hw' => hw w (List.mem_of_mem_take hw')
      simp only [Program.sum_of_loop.body, e, bind_tc_ok, unc, sidx l i hi, bits_need _ (hat _ hi), here_need h _ (hat _ hi),
        ready_need _ (hat _ hi), larger_eq, Build.need_plan, nodeAt c _ (hat _ hi), lift, word_val (hm.trans_lt (by omega))]
      refine of_eq rfl ⟨_, rfl, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos l.val i.val hi]
      refine Prod.ext (need_congr _ ?_) (Prod.ext ?_ ?_)
      · simp only [Option.toList_some, List.forall_mem_append, List.forall_mem_singleton, isBits_iff]; tauto
      · simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, Forms.most_snoc]
      · simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · rintro it it' _ e rfl
      simp only [Program.sum_of_loop.body, e, bind_tc_ok, unc]
      exact of_eq rfl ⟨_, rfl, by simp⟩
  unfold Program.sum_of
  simp only [sidx l 0#usize h0, bind_tc_ok, show (0#usize).val = 0 from rfl, count_at c _ (hat 0 h0), loop, unc, wires_vec, node_need h]
  rfl

end Refine.SeedEngine.Batch.Full.Code
