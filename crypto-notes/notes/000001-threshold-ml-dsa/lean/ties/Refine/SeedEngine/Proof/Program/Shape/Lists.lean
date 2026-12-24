import Refine.SeedEngine.Proof.Program.Shape.Form
import Refine.SeedEngine.Proof.Plan.Consts
/-! # concat, claim and numbers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem Forms.max_eq : core.num.U32.MAX = set (2 ^ 32 - 1) := set_eq (by simp [core.num.U32.MAX, U32.rMax])
theorem concat_eq (W : Words64) {l : Slice _} (h : Can c (.concat l.val)) : Program.concat c l = ok (concat l.val c) := by
  obtain ⟨n, hb, hx, hc⟩ := h
  have h := hb
  have hf := h.modes.1
  have hs := h.small
  have hl := h.lengths.1
  simp only [Call.cost] at hc
  simp only [Call.Ok] at hx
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
      rw [Forms.max_eq]; exact this
    · obtain ⟨⟨hm, -⟩, hc'⟩ := hx _ (Forms.take_mem hi)
      rw [cap_eq] at hc'
      have hr := h.wire hm
      have hb : most ((l.val.take i.val).map fun x => (wire c x.1).ready.val) ≤ n := most_le fun x hx' => by
        obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hx'
        exact (h.wire (hx w (List.mem_of_mem_take hw')).1.1).2.2.1
      have hb' := word_val (show most ((l.val.take i.val).map fun x => (wire c x.1).ready.val) < 2 ^ 32 by omega)
      have sub : ((l.val.take i.val ++ [l.val[i.val]!]).map (·.2.2.val)).sum ≤ (l.val.map (·.2.2.val)).sum := by
        rw [getElem!_pos l.val _ hi, ← List.take_succ_eq_append_getElem hi]
        exact ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at sub
      have hs' := word_val (show ((l.val.take i.val).map (·.2.2.val)).sum < 2 ^ 32 by omega)
      have a1 := add_wide W (l.val[i.val]!).2.1 (l.val[i.val]!).2.2 (by omega)
      have a2 := word_wide W (show (l.val[i.val]!).2.1.val + (l.val[i.val]!).2.2.val < 2 ^ 64 by omega)
      have a3 := add_eq (word ((l.val.take i.val).map (·.2.2.val)).sum) (l.val[i.val]!).2.2 (by omega)
      simp only [Program.concat_loop.body, e, bind_tc_ok, unc, sidx l i hi, need_plan, nodeAt c _ hm, ringEq_eq, a1, a3, hs',
        fun p => count_at (need c p) _ hm, need_eq, fun p => here_eq (c := need c p) hf _ hm hr.1, need_need,
        fun p => ready_at (need c p) _ hm, larger_eq, need_wire, need_here, hb', List.map_append, List.map_singleton, Forms.most_snoc, lift,
        List.sum_append, List.sum_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      congr 4
      refine need_congr _ ?_
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, Bool.and_eq_true, decide_eq_true_eq, IsBits,
        UScalar.le_equiv, a2]
      tauto
    · simp only [Program.concat_loop.body, e, bind_tc_ok]; rfl
  unfold Program.concat
  simp only [key, bind_tc_ok, unc, Forms.toVec_eq]
  exact node_eq' (c := need c _) hf ok_bit (by simp only [need_plan]; omega) _ _ _ _

theorem Forms.and_assoc32 (a b d : U32) : a &&& (b &&& d) = a &&& b &&& d := by
  rw [UScalar.eq_equiv]; simp only [UScalar.val_and, Nat.and_assoc]
theorem knownBy_eq (f : Form) : knownBy c f = (wiresOf f).foldl (fun k w => k &&& (wire c w).known) (set (2 ^ 32 - 1)) := by
  rw [knownBy, Forms.wires_map, List.foldl_map]; rfl
theorem Named.lies {f : Form} (h : Named c f) (hl : f.products.val.length < 2 ^ 31 - 1) : Lies c f :=
  ⟨h.1, fun w hw => (h.2 w hw).1, hl⟩
theorem claim_eq (W : Words64) {f} (h : Can c (.claim f)) : Program.claim c f = ok (claim f c) := by
  obtain ⟨n, hb, hx, hc⟩ := h
  have h := hb
  simp only [Call.cost] at hc
  have hf : Lies c f := Named.lies hx (by have := Nat.le_mul_of_pos_right (f.products.val.length + 1) (show 0 < (head c f).count.val + 1 by omega); omega)
  have hl : c.plan.lines.val.length + 1 < 2 ^ 32 := by have := h.lines_le; omega
  have key (p : Prop) : Program.claim_loop ⟨0#usize, f.products.len⟩ (need c p) f.products core.num.U32.MAX = ok
      (need c p, (pairs f.products.val).foldl (fun k w => k &&& (wire c w).known) (set (2 ^ 32 - 1))) := by
    unfold Program.claim_loop
    rw [Forms.max_eq]
    refine Forms.take_loop f.products.val (fun (iter1, known1) => Program.claim_loop.body (need c p) f.products iter1 known1)
      (fun t => (pairs t).foldl (fun k w => k &&& (wire c w).known) (set (2 ^ 32 - 1))) (fun k => (need c p, k)) _ (by simp)
      (fun i it it' hi e => ?_) fun it it' s e => ?_
    · have m := Forms.take_mem hi
      have h1 := hf.mem (w := (f.products.val[i.val]!).1) (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, m, by simp⟩))
      have h2 := hf.mem (w := (f.products.val[i.val]!).2) (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, m, by simp⟩))
      simp only [Program.claim_loop.body, e, bind_tc_ok, unc, idx _ _ hi, need_plan, nodeAt c _ h1, nodeAt c _ h2, lift, Forms.and_assoc32]
      simp [pairs]
    · simp only [Program.claim_loop.body, e, bind_tc_ok]; rfl
  unfold Program.claim
  simp only [shape_eq W h hf, bind_tc_ok, unc, key]
  unfold claim
  rw [knownBy_eq, wiresOf]
  cases hlin : f.linear with
  | none =>
    have ef : ({ f with linear := none } : Form) = f := by rw [← hlin]
    simp only [bind_tc_ok, unc, ringEq_eq, need_eq, Forms.ruled_eq rule_claims, plain_eq, need_plan, push_eq _ _ hl,
      need_need, ef]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    simp [addLine, UScalar.eq_equiv (y := 0#u32)]
    tauto
  | some w =>
    have ef : ({ f with linear := some w } : Form) = f := by rw [← hlin]
    have h1 := hf.mem (w := w) (List.mem_append_right _ (by simp [hlin]))
    simp only [bind_tc_ok, unc, ringEq_eq, need_eq, Forms.ruled_eq rule_claims, plain_eq, need_plan, push_eq _ _ hl,
      need_need, ef, nodeAt c _ h1, lift]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    simp [addLine, UScalar.eq_equiv (y := 0#u32)]
    tauto

theorem Forms.tie_one (h : Sound c n) {t : Usize} (ht : t.val < c.plan.ties.val.length) : ∃ (v : alloc.vec.Vec Wire) (w : Usize),
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) c.plan.ties t = ok v ∧ v.val = [w] ∧ sides c.plan t.val = [w.val] ∧
      w.val < c.plan.nodes.val.length := by
  obtain ⟨w, e, hw⟩ := h.ties _ (Forms.take_mem ht)
  exact ⟨_, w, idx _ _ ht, e, by rw [sides, e]; rfl, hw⟩
theorem Forms.modulus_eq (h : Sound c n) {t : Usize} (ht : t.val < c.plan.ties.val.length) : Plan.modulus c.plan t = ok 0#usize := by
  obtain ⟨v, w, ev, e, -, hw⟩ := Forms.tie_one h ht
  have hr : RingOk (wire c w).ring := (h.wire hw).1
  have : (wire c w).ring ≠ .Short := by rcases hr with (a | a | a | a) | ⟨_, a | a, -⟩ | a | a | a | a <;> simp [a]
  unfold Plan.modulus
  simp only [ev, bind_tc_ok, Forms.empty_eq, e, idx v 0#usize (by simp [e]), show (0#usize).val = 0 from rfl,
    List.getElem!_cons_zero, nodeAt c _ hw, ringEq_eq, this, decide_false, List.cons_ne_nil, Bool.false_eq_true, if_false]
  rfl
theorem Forms.tied_eq (h : Sound c n) {t : Usize} (ht : t.val < c.plan.ties.val.length) : Plan.tied c.plan t = ok (word (tied c.plan t.val)) := by
  obtain ⟨v, w, ev, e, es, hw⟩ := Forms.tie_one h ht
  have hc := (h.wire hw).2.1
  have hs := h.small
  unfold Plan.tied Plan.tied_loop
  simp only [ev, bind_tc_ok]
  refine eq_ok (index_loop _ (fun j (s : Usize) => s.val = if j = 0 then 0 else (node c.plan w.val).count.val) _ _ _ _ (by simp) (by simp) ?_ ?_)
  · intro i it it' s hi e' hs'
    have hi0 : i.val = 0 := by simpa [e] using hi
    have hc' := eq_ok (count_spec c.plan w hw)
    simp only [hi0, if_true] at hs'
    have a := add_eq s (node c.plan w.val).count (by omega)
    simp only [Plan.tied_loop.body, e', bind_tc_ok, unc, ev, idx v i (by simp [e, hi0]), e, hi0, List.getElem!_cons_zero, hc', a]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [word_val (by omega), hs']; simp
  · intro it it' s e' hs'
    simp only [Plan.tied_loop.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, word_eq ?_⟩
    simp [hs', e, tied, es]
theorem Forms.moduli_eq : ∃ m : Modulus, Array.index_usize MODULI 0#usize = ok m ∧ m.value.val = q ∧ m.bits.val = 23 := by
  obtain ⟨m, e, h⟩ := spec_imp_exists (moduli_zero 0#usize rfl)
  exact ⟨m, e, h.2.2.1, h.2.2.2.2.1⟩
theorem numbers_loop_eq (p : Prop) (j count : Usize) (l : Slice (Wire × U32)) (hl : l.val.length < 2 ^ 31)
    (hw : ∀ b ∈ l.val, b.1.val < c.plan.nodes.val.length) : ∃ total : U64, total.val = (l.val.map (·.2.val)).sum ∧
    Program.numbers_loop ⟨0#usize, l.len⟩ (need c p) j l count 0#u64 = ok (need c (p ∧ ∀ b ∈ l.val, (wire c b.1).ring = .Bit ∧
      (wire c b.1).count = count ∧ (wire c b.1).known.val.testBit (j.val % 32)), total) := by
  unfold Program.numbers_loop
  have := index_loop (fun (iter1, self1, total1) => Program.numbers_loop.body j l count iter1 self1 total1)
    (fun k (s : Program × U64) => s.1 = need c (p ∧ ∀ b ∈ l.val.take k, (wire c b.1).ring = .Bit ∧ (wire c b.1).count = count ∧
      (wire c b.1).known.val.testBit (j.val % 32)) ∧ s.2.val = ((l.val.take k).map (·.2.val)).sum ∧ s.2.val ≤ k * 2 ^ 32)
    (fun s => s.1 = need c (p ∧ ∀ b ∈ l.val, (wire c b.1).ring = .Bit ∧ (wire c b.1).count = count ∧
      (wire c b.1).known.val.testBit (j.val % 32)) ∧ s.2.val = (l.val.map (·.2.val)).sum) 0#usize l.len (need c p, 0#u64) (by simp)
    ⟨need_congr _ (by simp), by simp, by simp⟩ ?_ ?_
  · obtain ⟨⟨a, b⟩, e, rfl, h2⟩ := spec_imp_exists this
    exact ⟨b, h2, e⟩
  · rintro i it it' ⟨_, total⟩ hi e ⟨rfl, h2, h3⟩
    have hi : i.val < l.val.length := by simpa using hi
    have hm := hw _ (Forms.take_mem hi)
    have hv : (l.val[i.val]!).2.val < 2 ^ 32 := (l.val[i.val]!).2.bv.isLt
    have hcast : (UScalar.cast .U64 (l.val[i.val]!).2).val = (l.val[i.val]!).2.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    simp only at h2 h3
    simp only [Program.numbers_loop.body, e, bind_tc_ok, unc, sidx l i hi, fun p => bits_eq (c := need c p) _ hm, need_plan, nodeAt c _ hm,
      mod32, shr_eq _ _ (show (word (j.val % 32)).val < 32 by rw [mod32_val]; omega), mod32_val, lift, need_eq, need_need, need_wire]
    step as ⟨t, ht⟩
    refine ⟨_, rfl, need_congr _ ?_, ?_, ?_⟩
    · rw [List.take_add_one, List.getElem?_eq_getElem hi, ← getElem!_pos l.val _ hi]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, decide_eq_true_eq, bit_one_iff]
      tauto
    · rw [List.take_add_one, List.getElem?_eq_getElem hi, ← getElem!_pos l.val _ hi]
      simp [ht, h2]
    · simp only [ht, hcast]; omega
  · rintro it it' ⟨_, total⟩ e ⟨rfl, h2, h3⟩
    simp only [Program.numbers_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> simp_all
theorem numbers_eq (_ : Words64) {j} {l : Slice _} {y} (h : Can c (.numbers j l.val y)) :
    Program.numbers c j l y = ok (numbers j l.val y c) := by
  obtain ⟨n, hb, ⟨hw, hy⟩, hc⟩ := h
  have h := hb
  simp only [Call.cost] at hc
  have hl : c.plan.numbers.val.length + 1 < 2 ^ 32 := by have := h.numbers_le; omega
  obtain ⟨m, em, hq, hbits⟩ := Forms.moduli_eq
  obtain ⟨two, e2, h2⟩ : ∃ x : U64, (1#u64 <<< m.bits : Result U64) = ok x ∧ x.val = 2 ^ 23 := by
    refine spec_imp_exists ?_
    step as ⟨x, hx⟩
    rw [hx, hbits]; simp [U64.size, U64.numBits]
  have fin (p : Prop) (count : Usize) := numbers_loop_eq p j count l (by omega) fun b hb => (hw b hb).1
  unfold Program.numbers
  cases y with
  | Direct i a =>
    obtain ⟨total, ht, e⟩ := fin (decide (a < m.value) = true) (word (tied c.plan i.val))
    simp only [Forms.modulus_eq h hy, bind_tc_ok, em, need_eq, need_plan, Forms.tied_eq h hy, unc]
    refine Forms.bind_eq e ?_
    simp only [bind_tc_ok, unc, e2, mod32, shr_eq _ _ (show (word (j.val % 32)).val < 32 by rw [mod32_val]; omega), mod32_val, lift,
      need_plan, Forms.toVec_eq, push_eq _ _ hl, need_need]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    by_cases hj : j.val < 32
    · simp only [numbers, need_refused]
      refine or_congr Iff.rfl (not_congr ?_)
      simp [countOf, bit_one_iff, UScalar.lt_equiv, ht, h2, hq, Nat.mod_eq_of_lt hj, hj, -Prod.forall]
      tauto
    · simp [numbers, UScalar.lt_equiv, hj]
  | Given s =>
    obtain ⟨total, ht, e⟩ := fin True c.plan.factors.val[s.val]!
    rw [need_true c trivial] at e
    simp only [idx _ _ hy, bind_tc_ok, unc, e, em, e2, mod32, shr_eq _ _ (show (word (j.val % 32)).val < 32 by rw [mod32_val]; omega),
      mod32_val, lift, need_plan, Forms.toVec_eq, push_eq _ _ hl, need_need, need_eq]
    refine congrArg ok (ext' rfl rfl rfl rfl rfl rfl ?_)
    by_cases hj : j.val < 32
    · simp only [numbers, need_refused]
      refine or_congr Iff.rfl (not_congr ?_)
      simp [countOf, bit_one_iff, UScalar.lt_equiv, ht, h2, Nat.mod_eq_of_lt hj, hj, -List.getElem!_eq_getElem?_getD, -Prod.forall]
      tauto
    · simp [numbers, UScalar.lt_equiv, hj]

end Refine.SeedEngine.Batch.Build.Code
