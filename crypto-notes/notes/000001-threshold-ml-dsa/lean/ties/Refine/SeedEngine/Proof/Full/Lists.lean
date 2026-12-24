import Refine.SeedEngine.Proof.Full.First
/-! # concat, claim, numbers, picks, ties and parts -/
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
open Build (concat claim knownBy)
open Build.Code (bits_need ready_need count_need max_eq' knownBy_eq Forms.and_assoc32 numbers_loop_eq)

theorem concat_eq [Mode] (W : Words64) (h : Firm c n) (l : Slice (Wire × Usize × Usize))
    (hx : ∀ x ∈ l.val, x.1.val < c.plan.nodes.val.length ∧ x.2.1.val < cap) (hc : (l.val.map (·.2.2.val)).sum < 2 ^ 31) :
    Program.concat c l = ok (concat l.val c) := by
  have hs := h.small
  have key : Program.concat_loop ⟨0#usize, l.len⟩ c l 0#usize 0#usize core.num.U32.MAX = ok
      (need c (∀ x ∈ l.val, IsBits c x.1 (wire c x.1).count ∧ x.2.1.val + x.2.2.val ≤ (wire c x.1).count.val),
        word (l.val.map (·.2.2.val)).sum, word (most (l.val.map fun x => (wire c x.1).ready.val)),
        l.val.foldl (fun k x => k &&& (wire c x.1).known) (set (2 ^ 32 - 1))) := by
    unfold Program.concat_loop
    have := Forms.take_loop l.val (fun (iter1, self1, count1, ready1, known1) => Program.concat_loop.body l iter1 self1 count1 ready1 known1)
      (fun t => (need c (∀ x ∈ t, IsBits c x.1 (wire c x.1).count ∧ x.2.1.val + x.2.2.val ≤ (wire c x.1).count.val),
        word (t.map (·.2.2.val)).sum, word (most (t.map fun x => (wire c x.1).ready.val)),
        t.foldl (fun k x => k &&& (wire c x.1).known) (set (2 ^ 32 - 1)))) id l.len (by simp) (fun i it it' hi e => ?_) fun it it' s e => ?_
    · rw [need_true _ (by simp)] at this
      rw [max_eq']; exact this
    · obtain ⟨hm, hc'⟩ := hx _ (Forms.take_mem hi)
      rw [cap_eq] at hc'
      have hr := h.wire hm
      have hb : most ((l.val.take i.val).map fun x => (wire c x.1).ready.val) ≤ n := most_le fun x hx' => by
        obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hx'
        exact (h.wire (hx w (List.mem_of_mem_take hw')).1).2.2.1
      have hb' := word_val (show most ((l.val.take i.val).map fun x => (wire c x.1).ready.val) < 2 ^ 32 by omega)
      have sub : ((l.val.take i.val ++ [l.val[i.val]!]).map (·.2.2.val)).sum ≤ (l.val.map (·.2.2.val)).sum := by
        rw [getElem!_pos l.val _ hi, ← List.take_succ_eq_append_getElem hi]
        exact ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at sub
      have hs' := word_val (show ((l.val.take i.val).map (·.2.2.val)).sum < 2 ^ 32 by omega)
      have a1 := add_wide W (l.val[i.val]!).2.1 (l.val[i.val]!).2.2 (by omega)
      have a2 := word_wide W (show (l.val[i.val]!).2.1.val + (l.val[i.val]!).2.2.val < 2 ^ 64 by omega)
      have a3 := add_eq (word ((l.val.take i.val).map (·.2.2.val)).sum) (l.val[i.val]!).2.2 (by omega)
      simp only [Program.concat_loop.body, e, bind_tc_ok, unc, sidx l i hi, Build.need_plan, nodeAt c _ hm, ringEq_eq, a1, a3, hs',
        fun p => count_at (need c p) _ hm, need_eq, fun p => here_eq (c := need c p) _ hm hr.1, need_need,
        fun p => ready_at (need c p) _ hm, larger_eq, Build.Code.need_wire, need_here, hb', List.map_append, List.map_singleton, Forms.most_snoc,
        lift, List.sum_append, List.sum_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 4
      refine need_congr _ ?_
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, Bool.and_eq_true, decide_eq_true_eq, isBits_iff,
        UScalar.le_equiv, a2]
      tauto
    · simp only [Program.concat_loop.body, e, bind_tc_ok]; rfl
  unfold Program.concat
  simp only [key, bind_tc_ok, unc, Forms.toVec_eq]
  exact node_need h ..

/-- On bits the rules on a form are those of plain programs. -/
theorem shaped_bits {f : Form} (e : (head c f).ring = .Bit) : Shaped c f ↔ Build.Shaped c f := by
  refine forall₂_congr fun w hw => and_congr_right fun a => and_congr_right fun _ => and_congr_left fun b => ?_
  rw [Forms.wires_map] at hw
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
  have r : (wire c x).ring = .Bit := a.trans e
  unfold Here Build.Here
  rw [word_of_val, r, slotOf_bit, Build.slotOf_bit]
variable [M : Mode]
theorem claim_eq (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) : Program.claim c f = ok (claim f c) := by
  have hl : c.plan.lines.val.length + 1 < 2 ^ 32 := by have := h.lens; omega
  have key (p : Prop) : Program.claim_loop ⟨0#usize, f.products.len⟩ (need c p) f.products core.num.U32.MAX = ok
      (need c p, (pairs f.products.val).foldl (fun k w => k &&& (wire c w).known) (set (2 ^ 32 - 1))) := by
    unfold Program.claim_loop
    rw [max_eq']
    refine Forms.take_loop f.products.val (fun (iter1, known1) => Program.claim_loop.body (need c p) f.products iter1 known1)
      (fun t => (pairs t).foldl (fun k w => k &&& (wire c w).known) (set (2 ^ 32 - 1))) (fun k => (need c p, k)) _ (by simp)
      (fun i it it' hi e => ?_) fun it it' s e => ?_
    · have m := Forms.take_mem hi
      have h1 := hf.mem (w := (f.products.val[i.val]!).1) (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, m, by simp⟩))
      have h2 := hf.mem (w := (f.products.val[i.val]!).2) (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, m, by simp⟩))
      simp only [Program.claim_loop.body, e, bind_tc_ok, unc, idx _ _ hi, Build.need_plan, nodeAt c _ h1, nodeAt c _ h2, lift, Forms.and_assoc32]
      simp [pairs]
    · simp only [Program.claim_loop.body, e, bind_tc_ok]; rfl
  have sh : ∀ p, (Shaped c f ∧ Build.Starred c f) ∧ (head c f).ring = .Bit ∧ p ↔
      Build.Shaped c f ∧ (head c f).ring = .Bit ∧ p ∧ Build.Starred c f := fun p =>
    ⟨fun ⟨⟨a, b⟩, d, e⟩ => ⟨(shaped_bits d).1 a, d, e, b⟩, fun ⟨a, d, e, b⟩ => ⟨⟨(shaped_bits d).2 a, b⟩, d, e⟩⟩
  unfold Program.claim
  simp only [shape_eq W h hf, bind_tc_ok, unc, key]
  unfold claim
  rw [knownBy_eq, wiresOf, ← need_congr c (sh _)]
  cases hlin : f.linear with
  | none =>
    have ef : ({ f with linear := none } : Form) = f := by rw [← hlin]
    simp only [bind_tc_ok, unc, ringEq_eq, need_eq, Forms.ruled_eq rule_claims, plain_eq, Build.need_plan, push_eq _ _ hl,
      need_need, ef]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    simp [addLine, UScalar.eq_equiv (y := 0#u32)]
  | some w =>
    have ef : ({ f with linear := some w } : Form) = f := by rw [← hlin]
    have h1 := hf.mem (w := w) (List.mem_append_right _ (by simp [hlin]))
    simp only [bind_tc_ok, unc, ringEq_eq, need_eq, Forms.ruled_eq rule_claims, plain_eq, Build.need_plan, push_eq _ _ hl,
      need_need, ef, nodeAt c _ h1, lift]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    simp [addLine, UScalar.eq_equiv (y := 0#u32)]

theorem side_lt (h : Firm c n) {t : ℕ} (ht : t < c.plan.ties.val.length) {w : Usize} (hw : w ∈ (c.plan.ties.val[t]!).val) :
    w.val < c.plan.nodes.val.length := (h.ties t ht).2 _ (List.mem_map_of_mem hw)
theorem modulus_eq (h : Firm c n) {t : Usize} (ht : t.val < c.plan.ties.val.length) :
    Plan.modulus c.plan t = ok (word (if ShortTie c.plan t.val then 1 else 0)) := by
  unfold Plan.modulus ShortTie sides
  simp only [idx _ _ ht, bind_tc_ok, Forms.empty_eq, decide_eq_true_eq]
  have hw := fun w => side_lt h ht (w := w)
  generalize c.plan.ties.val[t.val]! = v at *
  cases e : v.val with
  | nil => simp [nats, UScalar.cast_fromBool, Build.Code.zero_word]; rfl
  | cons w l =>
    have := hw w (by simp [e])
    rw [if_neg (by simp), idx v 0#usize (by simp [e])]
    simp only [e, show (0#usize).val = 0 from rfl, List.getElem!_cons_zero, bind_tc_ok, nodeAt c _ this, ringEq_eq, wire]
    by_cases r : (node c.plan w.val).ring = .Short <;> simp [nats, r, UScalar.cast_fromBool, Build.Code.zero_word, Build.Code.one_word] <;>
      exact UScalar.eq_of_val_eq (by first | rfl | (rcases System.Platform.numBits_eq with e | e <;> simp [UScalar.val, e]))
theorem tied_eq (h : Firm c n) {t : Usize} (ht : t.val < c.plan.ties.val.length) : Plan.tied c.plan t = ok (word (tied c.plan t.val)) := by
  have hs := h.small
  have hn := (h.ties _ ht).1
  have hw := fun w => side_lt h ht (w := w)
  unfold Plan.tied Plan.tied_loop
  simp only [idx _ _ ht, bind_tc_ok]
  have ev := idx _ t ht
  have e0 : tied c.plan t.val = ((c.plan.ties.val[t.val]!).val.map fun x : Wire => (node c.plan x.val).count.val).sum := by
    simp only [tied, sides, nats, List.map_map]; rfl
  rw [e0] at hn ⊢
  generalize c.plan.ties.val[t.val]! = v at *
  have := Forms.take_loop v.val (fun (iter1, sum1) => Plan.tied_loop.body c.plan.terms c.plan.parties c.plan.nodes c.plan.steps c.plan.publics
    c.plan.lines c.plan.regions c.plan.ties c.plan.numbers c.plan.factors c.plan.factors_ready c.plan.own_wires c.plan.link c.plan.weighed
    c.plan.folds c.plan.run c.plan.checks c.plan.covered c.plan.rounds c.plan.firm c.plan.seals t iter1 sum1)
    (fun l => word (l.map fun x : Wire => (node c.plan x.val).count.val).sum) id v.len (by simp) (fun i it it' hi e => ?_)
    fun it it' s e => ?_
  · rwa [List.map_nil, List.sum_nil, Build.Code.zero_word] at this
  · have sub : ((v.val.take i.val ++ [v.val[i.val]!]).map fun x : Wire => (node c.plan x.val).count.val).sum ≤
        (v.val.map fun x : Wire => (node c.plan x.val).count.val).sum := by
      rw [getElem!_pos v.val _ hi, ← List.take_succ_eq_append_getElem hi]
      exact ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at sub
    have hc := eq_ok (count_spec c.plan _ (hw _ (Forms.take_mem hi)))
    simp only [Plan.tied_loop.body, e, bind_tc_ok, unc, ev, idx v i hi, hc]
    rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega), bind_tc_ok, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  · simp only [Plan.tied_loop.body, e, bind_tc_ok]; rfl
omit M in
theorem moduli_eq (k : ℕ) (hk : k ≤ 1) : ∃ m : Modulus, Array.index_usize MODULI (word k) = ok m ∧ m.value.val = (if k = 0 then q else 1021) ∧
    ∃ x : U64, (1#u64 <<< m.bits : Result U64) = ok x ∧ x.val = 2 ^ (if k = 0 then 23 else 10) := by
  have shift (b : Usize) (j : ℕ) (e : b.val = j) (hj : j < 64) : ∃ x : U64, (1#u64 <<< b : Result U64) = ok x ∧ x.val = 2 ^ j := by
    refine spec_imp_exists ?_
    step as ⟨x, hx⟩
    rw [hx, e, Nat.one_shiftLeft, U64.size, U64.numBits]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hj)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain ⟨m, e, a, b⟩ := Build.Code.Forms.moduli_eq
    exact ⟨m, by rwa [Build.Code.zero_word], a, shift _ _ b (by norm_num)⟩
  · refine ⟨⟨.Short, .P26, fp.MOD, SHORT_SUMS, 10#usize, SHORT_QUOTIENT_BITS⟩, ?_, by unfold fp.MOD; rfl, shift _ _ rfl (by norm_num)⟩
    rw [Build.Code.one_word]
    refine eq_ok ?_
    unfold MODULI
    step as ⟨x, hx⟩
    exact hx
theorem numbers_eq (h : Firm c n) (j : Usize) (l : Slice (Wire × U32)) (y : Factors) (hw : ∀ b ∈ l.val, b.1.val < c.plan.nodes.val.length)
    (hy : (Build.Call.numbers j [] y).Ok c) (hc : l.val.length < 2 ^ 31) : Program.numbers c j l y = ok (numbers j l.val y c) := by
  have hl : c.plan.numbers.val.length + 1 < 2 ^ 32 := by have := h.lens; omega
  obtain ⟨m, em, hq, two, e2, h2⟩ := moduli_eq (modulusOf c.plan y) (by cases y <;> simp only [modulusOf] <;> first | omega | (split <;> omega))
  have fin (p : Prop) (count : Usize) := numbers_loop_eq (c := c) p j count l hc hw
  unfold Program.numbers
  cases y with
  | Direct i a =>
    obtain ⟨total, ht, e⟩ := fin (decide (a < m.value) = true) (word (tied c.plan i.val))
    have e0 : Plan.modulus c.plan i = ok (word (modulusOf c.plan (.Direct i a))) := modulus_eq h hy.2
    simp only [e0, bind_tc_ok, em, need_eq, Build.need_plan, tied_eq h hy.2, unc]
    refine Forms.bind_eq e ?_
    simp only [bind_tc_ok, unc, e2, mod32, shr_eq _ _ (show (word (j.val % 32)).val < 32 by rw [mod32_val]; omega), mod32_val, lift,
      Build.need_plan, Forms.toVec_eq, push_eq _ _ hl, need_need]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    by_cases hj : j.val < 32
    · simp only [numbers, Build.Code.need_refused]
      refine or_congr Iff.rfl (not_congr ?_)
      simp [countOf, bit_one_iff, UScalar.lt_equiv, ht, h2, hq, Nat.mod_eq_of_lt hj, hj, -Prod.forall]
      tauto
    · simp [numbers, UScalar.lt_equiv, hj]
  | Given s =>
    obtain ⟨total, ht, e⟩ := fin True c.plan.factors.val[s.val]!
    rw [need_true c trivial] at e
    simp only [modulusOf, Build.Code.zero_word] at em h2
    simp only [idx _ _ hy.2, bind_tc_ok, unc, e, em, e2, mod32, shr_eq _ _ (show (word (j.val % 32)).val < 32 by rw [mod32_val]; omega),
      mod32_val, lift, Build.need_plan, Forms.toVec_eq, push_eq _ _ hl, need_need, need_eq]
    refine congrArg ok (ext' (by simp only [numbers, modulusOf, Build.Code.zero_word]; rfl) rfl rfl rfl rfl rfl ?_)
    by_cases hj : j.val < 32
    · simp only [numbers, Build.Code.need_refused]
      refine or_congr Iff.rfl (not_congr ?_)
      simp [countOf, modulusOf, bit_one_iff, UScalar.lt_equiv, ht, h2, Nat.mod_eq_of_lt hj, hj, -List.getElem!_eq_getElem?_getD, -Prod.forall]
      tauto
    · simp [numbers, UScalar.lt_equiv, hj]

end Refine.SeedEngine.Batch.Full.Code
