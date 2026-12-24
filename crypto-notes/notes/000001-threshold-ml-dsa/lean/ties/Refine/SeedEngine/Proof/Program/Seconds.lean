import Refine.SeedEngine.Proof.Program.More
import Refine.SeedEngine.Proof.Program.Shape.Form
/-! # Sources with second forms, low bits and the width of the check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem checkRing_eq (c : Program) (b : Usize) : Program.check_ring c b = ok (checkRing b c) := by
  unfold Program.check_ring
  simp only [core.ops.range.RangeInclusive.new, bind_tc_ok, contains_usize, need_eq]
  rw [need_congr c (q := 1 ≤ b.val ∧ b.val ≤ 41) (by simp)]; rfl
theorem second_code (h : Sound c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) {ring : Ring} (hr : RingOk ring) :
    Program.second c w ring = ok (second w ring false c) := by
  unfold Program.second second
  rw [nodeAt c w hw, bind_tc_ok]
  cases (wire c w).op <;> try rfl
  simp only [count_at c w hw, bind_tc_ok]
  exact node_eq' h.modes.1 hr (by have := (Sound.lens h).1; omega) ..
theorem low_eq (h : Sound c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) : Program.low c w = ok (low w c) := by
  have e (p : Prop) (hp : p ↔ Binary (wire c w).ring ∧ (wire c w).sealed = false) :
      (do let self2 ← Program.here (need c p) w
          let i ← Program.count self2 w
          let i1 ← Program.ready self2 w
          Program.node self2 .Bit i i1 0#u32 (.Low w)) = ok (low w c) := by
    simp only [here_need h _ hw, count_need _ hw, ready_need _ hw, bind_tc_ok, node_need h _ ok_bit]
    rw [low, need_congr c (q := Binary (wire c w).ring ∧ (wire c w).sealed = false ∧ Here c w) (by rw [hp, and_assoc])]
  unfold Program.low
  rw [nodeAt c w hw, bind_tc_ok]
  cases hr : (wire c w).ring <;> simp only [nodeAt c w hw, need_eq, bind_tc_ok] <;> exact e _ (by simp [hr, Binary])
theorem wire_last (h : Sound c n) {d : Program} {x : Node} (e : d.plan.nodes = snoc c.plan.nodes x) :
    wire d (word c.plan.nodes.val.length) = x := by rw [wire, node, e, h.word_nodes, h.snoc_nodes, getElem!_snoc]
theorem room_word (count : Usize) {ring : Ring} (e : room ring count.val = count.val) : word (room ring count.val) = count := by
  rw [e, word_of_val]
theorem sourceUp_eq (W : Words64) (h : Sound c n) (count : Usize) (hc : n + 2 * count.val + 4 < 2 ^ 31) :
    Program.source_up c count = ok (sourceUp count c) := by
  have a := h.drawnAs (m := n + count.val + 1) (by omega) .Source .All (count := count) c.slot false ok_17 unit_up le_rfl (by omega)
  have e := drawnAs_eq W (lite h) .Source .All ok_17 count .Up c.slot (by show n + count.val < _; omega)
  rw [room_word count rfl, show zRing 17 = .Z 17#usize from congrArg Ring.Z (word_eq (x := 17#usize) rfl).symm] at e
  rw [show zRing 17 = .Z 17#usize from congrArg Ring.Z (word_eq (x := 17#usize) rfl).symm] at a
  have lt : (word c.plan.nodes.val.length).val < (drawnAs .Source .All (.Z 17#usize) count .Up c.slot false c).2.plan.nodes.val.length := by
    rw [h.word_nodes, drawnAs_nodes, h.snoc_nodes]; simp
  have o := congrArg Node.op (wire_last h (drawnAs_nodes c .Source .All (.Z 17#usize) count .Up c.slot false))
  unfold Program.source_up sourceUp
  rw [show zRing 17 = .Z 17#usize from congrArg Ring.Z (word_eq (x := 17#usize) rfl).symm]
  simp only [e, bind_tc_ok, unc, one_idx, second_code a lt ok_p, drawnAs_fst, second_eq _ o, addNode_fst, addNode_nodes,
    idxMut_last _ _ (lt_trans (by omega) (Sound.lens a).1 : (drawnAs .Source .All (.Z 17#usize) count .Up c.slot false c).2.plan.nodes.val.length + 1 < _)]
  rfl
theorem sourceDown_eq (W : Words64) (h : Sound c n) (count : Usize) (hc : n + 2 * count.val + 4 < 2 ^ 31) :
    Program.source_down c count = ok (sourceDown count c) := by
  have a := h.drawnAs (m := n + count.val + 1) (by omega) .Source .All (count := count) c.slot true ok_p unit_down le_rfl (by omega)
  have e := drawnAs_eq W (lite h) .Source .All ok_p count .Down c.slot (by show n + count.val < _; omega)
  rw [room_word count rfl] at e
  have lt : (word c.plan.nodes.val.length).val < (drawnAs .Source .All .P count .Down c.slot true c).2.plan.nodes.val.length := by
    rw [h.word_nodes, drawnAs_nodes, h.snoc_nodes]; simp
  have s := second_code a lt ok_41
  unfold Program.source_down sourceDown
  rw [show zRing 41 = .Z 41#usize from congrArg Ring.Z (word_eq (x := 41#usize) rfl).symm] at s ⊢
  simp only [e, bind_tc_ok, unc, one_idx, drawnAs_nodes, idxMut_last _ _ (show c.plan.nodes.val.length + 1 < 2 ^ 32 by have := (Sound.lens h).1; omega)]
  exact Forms.bind_eq s rfl

/-! ## A small source -/
/-- The program after k wires of such a source, where the first j of them are sealed and have the unit u'. -/
def slotted (c : Program) (ring : Ring) (count : Usize) (u u' : program.Unit) (k j : ℕ) : Program :=
  { c with
    plan.nodes := vec (c.plan.nodes.val ++ (List.range k).map fun s =>
      ⟨ring, count, 0#usize, 0#u32, false, word s, decide (s < j), .Drawn (word (c.plan.regions.val.length + s)) 0#usize⟩)
    plan.regions := vec (c.plan.regions.val ++ (List.range k).map fun s => apartRegionAs .Source ring count (word s)
      (if 0 < s then some (word c.plan.regions.val.length) else none) (if s < j then u' else u))
    refused := c.refused || (decide (0 < k) && !decide (0 < count.val)) }
theorem inSlots_slotted (h : Sound c n) (ring : Ring) (count : Usize) (u u' : program.Unit) (b : Bool) (k m : ℕ) (hk : k ≤ m) (hm : m ≤ 16) :
    (inSlotsAs c ring count (if b then u' else u) b k).2 = slotted c ring count u u' k (if b then m else 0) := by
  obtain ⟨l1, -, -, -, l5, -⟩ := Sound.lens h
  have := h.small; have := h.lengths.1; have := h.regions_le
  induction k with
  | zero => simp [inSlotsAs, slotted]; rfl
  | succ k ih =>
    rw [inSlotsAs_succ, ih (by omega)]
    have d : decide (k < if b then m else 0) = b := by cases b <;> simp; omega
    have d' : (if k < (if b then m else 0) then u' else u) = if b then u' else u := by cases b <;> simp; omega
    refine ext'' ?_ rfl rfl rfl rfl rfl (by simp [slotted]; omega)
    simp only [apartAs, addNode, need_plan, slotted, snoc, List.range_succ, List.map_append, List.map_cons, List.map_nil, d, d', apartRegionAs]
    rw [vec_val (by simp; omega), vec_val (by simp; omega)]
    simp
theorem set_range {α : Type} [Inhabited α] (l : List α) (g g' : ℕ → α) {k j : ℕ} (hj : j < k) (e : ∀ s ≠ j, g' s = g s) :
    (l ++ (List.range k).map g)[l.length + j]! = g j ∧ (l ++ (List.range k).map g).set (l.length + j) (g' j) = l ++ (List.range k).map g' := by
  refine ⟨by simp [List.getElem?_append_right, hj], ?_⟩
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]
  refine congrArg _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.getElem_set]
  split <;> simp_all [eq_comm (a := j)]
theorem sourceSmall_code (W : Words64) (h : Sound c n) (count : Usize) (hc : n + 18 * (count.val + 2) < 2 ^ 31) :
    Program.source_small c count = ok (sourceSmall count c) := by
  have hs := h.slots_le
  have := h.lengths.1; have := h.regions_le
  have z : zRing 17 = .Z 17#usize := congrArg Ring.Z (word_eq (x := 17#usize) rfl).symm
  have hm := Nat.mul_le_mul_right (count.val + 1) hs
  obtain ⟨-, -, -, l⟩ := h.inSlotsAs ok_17 count (unitOf_ok (zRing 17)) false _ le_rfl le_rfl (by show n + _ * (count.val + 1) < _; omega)
  obtain ⟨-, -, -, l'⟩ := h.inSlotsAs ok_17 count unit_small true _ le_rfl le_rfl (by show n + _ * (count.val + 1) < _; omega)
  obtain ⟨a, e0, lt⟩ := h.small_first count (by omega)
  have s0 := inSlots_slotted h (zRing 17) count (unitOf (zRing 17)) .Small false _ _ le_rfl hs
  have s1 := inSlots_slotted h (zRing 17) count (unitOf (zRing 17)) .Small true _ _ le_rfl hs
  simp only [Bool.false_eq_true, if_false, if_true] at s0 s1
  have k0 : 0 < c.plan.terms.slots.val := Nat.zero_lt_of_lt h.slot
  generalize hk : c.plan.terms.slots.val = k at *
  have lv := vec_val (l := (List.range k).map fun i => word (c.plan.nodes.val.length + i)) (by simp; omega)
  have loop : Program.source_small_loop ⟨0#usize, (vec ((List.range k).map fun i => word (c.plan.nodes.val.length + i))).len⟩
      (slotted c (zRing 17) count (unitOf (zRing 17)) .Small k 0) c.plan.regions.len (vec ((List.range k).map fun i =>
        word (c.plan.nodes.val.length + i))) = ok (slotted c (zRing 17) count (unitOf (zRing 17)) .Small k k) := by
    unfold Program.source_small_loop
    refine eq_ok (index_loop _ (fun j x => x = slotted c (zRing 17) count (unitOf (zRing 17)) .Small k j) _ _ _ _ (by simp) rfl ?_ ?_)
    · rintro i it it' _ hi e rfl
      have hi : i.val < k := by simpa [lv] using hi
      have w1 := word_val (show c.plan.regions.val.length + i.val < 2 ^ 32 by omega)
      have w2 := word_val (show c.plan.nodes.val.length + i.val < 2 ^ 32 by omega)
      have r := set_range c.plan.regions.val (fun s => apartRegionAs .Source (zRing 17) count (word s)
        (if 0 < s then some (word c.plan.regions.val.length) else none) (if s < i.val then .Small else unitOf (zRing 17)))
        (fun s => apartRegionAs .Source (zRing 17) count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none)
          (if s < i.val + 1 then .Small else unitOf (zRing 17))) hi fun s hs => by simp only [show s < i.val + 1 ↔ s < i.val by omega]
      have x := set_range c.plan.nodes.val (fun s => (⟨zRing 17, count, 0#usize, 0#u32, false, word s, decide (s < i.val),
        .Drawn (word (c.plan.regions.val.length + s)) 0#usize⟩ : Node)) (fun s => ⟨zRing 17, count, 0#usize, 0#u32, false, word s,
          decide (s < i.val + 1), .Drawn (word (c.plan.regions.val.length + s)) 0#usize⟩) hi
        fun s hs => by simp only [show s < i.val + 1 ↔ s < i.val by omega]
      have ia : (List.map (fun i => word (c.plan.nodes.val.length + i)) (List.range k))[i.val]! = word (c.plan.nodes.val.length + i.val) := by
        simp [hi]
      simp only [Program.source_small_loop.body, e, bind_tc_ok, unc, slotted]
      rw [add_eq _ _ (by simp; omega), bind_tc_ok, show c.plan.regions.len.val = c.plan.regions.val.length by simp,
        idxMut _ _ (by rw [w1, vec_val (by simp; omega)]; simp; omega), bind_tc_ok, unc, idx _ _ (by simpa [lv] using hi), bind_tc_ok, lv, ia,
        idxMut _ _ (by rw [w2, vec_val (by simp; omega)]; simp; omega), bind_tc_ok, unc, w1, w2, vec_val (by simp; omega), vec_val (by simp; omega),
        r.1, x.1]
      refine of_eq rfl ⟨_, rfl, ?_⟩
      rw [← r.2, ← x.2]
      simp [apartRegionAs]
    · rintro it it' _ e rfl
      simp only [Program.source_small_loop.body, e, bind_tc_ok, unc]
      exact of_eq rfl ⟨_, rfl, by simp [lv]⟩
  have f : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire) (vec ((List.range k).map fun i => word (c.plan.nodes.val.length + i)))
      0#usize = ok (word c.plan.nodes.val.length) := by
    rw [← e0, l', idx _ _ (by rw [lv]; simpa using k0), lv]; rfl
  have b := a.second (m := n + 16 * (count.val + 1) + 1) (by omega) (w := word c.plan.nodes.val.length) (by rw [h.word_nodes]; exact lt) ok_p
    false le_rfl
  have lt' : (word c.plan.nodes.val.length).val < (second (word c.plan.nodes.val.length) .P false
      (inSlotsAs c (zRing 17) count .Small true k).2).2.plan.nodes.val.length := by
    rw [h.word_nodes]
    unfold second; split
    · rw [addNode_nodes, a.snoc_nodes]; simp; omega
    · exact lt
  have ev := everywhere_as W h ok_17 count le_rfl (by show n + 16 * (count.val + 1) < _; omega)
  unfold Program.source_small
  rw [← z, sourceSmall_eq, ev, hk]
  simp only [bind_tc_ok, unc, Prod.map_fst, Prod.map_snd, id, l, s0, loop, ← s1, f, e0,
    second_code a (by rw [h.word_nodes]; exact lt) ok_p, second_code b lt' ok_res]
  rw [l']

end Refine.SeedEngine.Batch.Build.Code
