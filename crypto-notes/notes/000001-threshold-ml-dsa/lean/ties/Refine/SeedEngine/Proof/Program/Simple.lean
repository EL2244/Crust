import Refine.SeedEngine.Proof.Program.Basic
/-! # The calls that add one wire, place or tie -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem turnTo_eq {s : Usize} (hs : s.val < c.plan.terms.slots.val) : Program.turn_to c s = ok (turnTo s c) := by
  unfold Program.turn_to
  rw [need_eq, bind_tc_ok, need_true c (by simpa using hs)]; rfl
theorem output_eq {w : Usize} (hw : w.val < c.plan.nodes.val.length) : Program.output c w = ok (output w c) := by
  unfold Program.output
  rw [idxMut _ _ hw, bind_tc_ok]; rfl
theorem paired_eq (W : Words64) (h : Sound c n) (count : Usize) (hc : n + 2 * count.val + 4 < 2 ^ 31) :
    Program.paired c count = ok (paired count c) := by
  obtain ⟨-, -, -, -, l5, -⟩ := Sound.lens h
  have hr : RingOk .Residue := ok_res
  have h' := h.apart (m := n + count.val + 1) (by omega) .Source (count := count) (slot := 0#usize) (copy := none) hr (by simp [room]) (by omega)
    (by have := h.slot; simp; omega) (by simp)
  unfold Program.paired paired
  rw [apart_eq W h _ hr _ _ _ (by omega), bind_tc_ok]
  simp only [unc, apart_slot, apart_regions, UScalar.eq_equiv (x := c.slot), last_eq _ _ (show c.plan.regions.val.length + 1 < _ by omega), bind_tc_ok]
  rw [apart_eq W h' _ hr _ _ _ (by omega), bind_tc_ok]
  split <;> rename_i e
  · rw [if_pos (by simpa using e)]
  · rw [if_neg (by simpa using e)]; rfl
theorem ofSet_eq (W : Words64) (h : Sound c n) (U : U32) (count ready : Usize) :
    Program.of_set c U count ready = ok (ofSet U count ready c) := by
  obtain ⟨l1, -⟩ := Sound.lens h
  unfold Program.of_set
  rw [knows_eq W h.terms, bind_tc_ok, unc, node_eq' (by exact h.modes.1) ok_bit (by simp only [need_plan]; omega)]; rfl
theorem givenPublic_eq (h : Sound c n) (count ready : Usize) : Program.given_public c count ready = ok (givenPublic count ready c) := by
  obtain ⟨-, -, l3, -⟩ := Sound.lens h
  unfold Program.given_public
  rw [shown_eq' (by omega)]; rfl
section
variable (h : Sound c n) (p : Prop) {w : Usize} (hw : w.val < c.plan.nodes.val.length)
include h hw
theorem here_need : Program.here (need c p) w = ok (need c (p ∧ Here c w)) := by
  rw [here_eq (c := need c p) h.modes.1 w hw (h.wire hw).1, need_need]; rfl
omit h
theorem bits_need (count : Usize) : Program.bits (need c p) w count = ok (need c (p ∧ (wire c w).ring = .Bit ∧ (wire c w).count = count)) := by
  rw [bits_eq (c := need c p) w hw, need_need]; rfl
theorem ready_need : Program.ready (need c p) w = ok (wire c w).ready := ready_at (need c p) w hw
theorem count_need : Program.count (need c p) w = ok (wire c w).count := count_at (need c p) w hw
end
theorem node_need (h : Sound c n) (p : Prop) {ring : Ring} (hr : RingOk ring) (count ready : Usize) (known : U32) (op : Op) :
    Program.node (need c p) ring count ready known op = ok (newNode ring count ready known op (need c p)) :=
  node_eq' (c := need c p) h.modes.1 hr (by have := (Sound.lens h).1; simp only [need_plan]; omega) ..
theorem xor_eq (h : Sound c n) {a b : Usize} (ha : a.val < c.plan.nodes.val.length) (hb : b.val < c.plan.nodes.val.length) :
    Program.xor c a b = ok (xor a b c) := by
  unfold Program.xor
  simp only [count_at c a ha, nodeAt c a ha, nodeAt c b hb, bind_tc_ok, lift, bits_eq a ha, bits_need _ hb, here_need h _ ha, here_need h _ hb,
    ready_need _ ha, ready_need _ hb, larger_eq, node_need h _ ok_bit]
  rw [xor, need_congr c (q := IsBits c a (wire c a).count ∧ IsBits c b (wire c a).count) (by simp only [IsBits]; tauto)]
theorem not_eq (h : Sound c n) {a : Usize} (ha : a.val < c.plan.nodes.val.length) : Program.not c a = ok (not a c) := by
  unfold Program.not
  simp only [count_at c a ha, need_plan, nodeAt c a ha, bind_tc_ok, bits_eq a ha, here_need h _ ha, ready_need _ ha, count_need _ ha,
    node_need h _ ok_bit]
  rw [not, need_congr c (q := IsBits c a (wire c a).count) (by simp only [IsBits]; tauto)]
theorem withPublic_eq (h : Sound c n) {a p : Usize} (ha : a.val < c.plan.nodes.val.length) (hp : p.val < c.plan.publics.val.length) (op : Op) :
    Program.with_public c a p op = ok (withPublic a p op c) := by
  unfold Program.with_public
  simp only [idx _ _ hp, need_plan, nodeAt c a ha, bind_tc_ok, bits_eq a ha, here_need h _ ha, ready_need _ ha, ringEq_eq, need_eq, need_need,
    readyPublic_at (need c _) p hp, larger_eq, node_need h _ ok_bit]
  rw [withPublic, need_congr c (q := IsBits c a (shown c.plan p.val).count ∧ (shown c.plan p.val).ring = .Bit)
    (by simp only [IsBits, shown, decide_eq_true_eq]; tauto)]
  rfl
theorem sum_eq (h : Sound c n) (U : U32) (count round : Usize) : Program.sum c U count round = ok (sum U count round c) := by
  unfold Program.sum
  exact told_code h round _ .Residue count _ fun a u c => ok ((a, u), c)
theorem tie_eq (h : Sound c n) {w : Usize} (hw : w.val < c.plan.nodes.val.length) : Program.tie c w = ok (tie w c) := by
  obtain ⟨-, -, -, -, -, l6, -⟩ := Sound.lens h
  have e : ∀ p, alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [w] p : Array Wire 1#usize)) = vec [w] := fun _ => vec_eq rfl
  unfold Program.tie
  simp only [nodeAt c w hw, bind_tc_ok, ringEq_eq, need_eq, lift, need_plan, e, push_eq _ _ (show c.plan.ties.val.length + 1 < _ by omega),
    last_eq _ _ (show c.plan.ties.val.length + 1 < _ by omega)]
  refine congrArg ok (Prod.ext rfl (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [tie, UScalar.eq_equiv (x := (wire c w).slot)]
theorem factors_eq (h : Sound c n) (count ready : Usize) : Program.factors c count ready = ok (factors count ready c) := by
  obtain ⟨-, -, -, -, -, -, -, l8⟩ := Sound.lens h
  unfold Program.factors
  simp only [larger_eq, bind_tc_ok, push_eq _ _ (show c.plan.factors.val.length + 1 < _ by omega),
    last_eq _ _ (show c.plan.factors.val.length + 1 < _ by omega)]
  rfl
theorem multiple_eq (a b : Usize) : core.num.Usize.is_multiple_of a b = ok (decide (b.val ∣ a.val)) := by
  unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of
  exact congrArg ok (Bool.eq_iff_iff.2 (by simp [Nat.dvd_iff_mod_eq_zero]))
theorem cut_eq (W : Words64) (h : Sound c n) (U : U32) (count : Usize) (k : Cut) (round : Usize) (hc : count.val < 2 ^ 32) :
    Program.cut c U count k round = ok (cut U count k round c) := by
  obtain ⟨-, l2, l3, -⟩ := Sound.lens h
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
  rw [step_eq' (by simp only [need_plan]; omega) (by exact h.kind.2), bind_tc_ok]
  simp only [unc, larger_eq, bind_tc_ok, count_eq, lift, cast_card, show (1#usize).val = 1 from rfl]
  rw [div_eq _ _ (by rw [hg]; omega), bind_tc_ok, hg, mul_wide W _ _ (by rw [hq, card_word]; nlinarith), bind_tc_ok, hq, card_word,
    shown_eq' (by simp only [addStep_publics, need_plan]; omega), bind_tc_ok, unc,
    shown_eq' (by simp only [addShown_publics, addStep_publics, need_plan]; rw [snoc_val _ (by omega)]; simp; omega), bind_tc_ok]
  simp only [unc, addShown_steps, addStep_steps, addStep_fst, need_plan, idxMut_last _ _ (show c.plan.steps.val.length + 1 < _ by omega), bind_tc_ok]
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
  simp [cut, bare, and_assoc]
theorem within_or (U V Z : U32) : Within (U ||| V) Z ↔ Within U Z ∧ Within V Z := by
  simp only [← within_iff, UScalar.eq_equiv_bv_eq]
  show (U.bv ||| V.bv) &&& ~~~Z.bv = 0#32 ↔ U.bv &&& ~~~Z.bv = 0#32 ∧ V.bv &&& ~~~Z.bv = 0#32
  rw [BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]
theorem bitAt_zero (U : U32) (i : ℕ) : bitAt U i = 0#u32 ↔ U.val < 2 ^ i := by
  rw [UScalar.eq_equiv, bitAt, set_val (n := U.val >>> i) ((Nat.shiftRight_le ..).trans_lt U.bv.isLt), Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
theorem new_eq' (W : Words64) (t : keys.Terms) (p : Parties) (ht : Valid t) : Program.new t p = ok (new t p) := by
  have h1 := ht.2.1; have h2 := ht.2.2.1
  have e := cast_f ht
  have g : runs.Growth.Insts.CoreDefaultDefault.default =
      ok ⟨false, vec [], 0#usize, 0#usize, 0#usize, vec [], (0#usize, 0#usize, 0#usize), 0#usize, 0#u64⟩ := by
    unfold runs.Growth.Insts.CoreDefaultDefault.default
    simp only [core.default.DefaultBool.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, TupleVUT.Insts.CoreDefaultDefault.default,
      bind_tc_ok, new_eq]
    rfl
  have m2 : 2#u32 * UScalar.cast .U32 t.f = ok (set (2 * t.f.val)) := by rw [mul32 _ _ (by simp [e]; omega), e]; rfl
  have m3 : 3#u32 * UScalar.cast .U32 t.f = ok (set (3 * t.f.val)) := by rw [mul32 _ _ (by simp [e]; omega), e]; rfl
  have v2 : (set (2 * t.f.val)).val = 2 * t.f.val := set_val (by omega)
  have v3 : (set (3 * t.f.val)).val = 3 * t.f.val := set_val (by omega)
  obtain ⟨a, b, c, d, f⟩ := p
  unfold Program.new new
  simp only [lift, bind_tc_ok, valid_eq W ht, if_true, shr_eq _ t.n (by omega), count_eq, m2, m3, g, new_eq, cast_card, bitAt_zero, within_iff,
    within_or, gt_iff_lt, UScalar.lt_equiv, v2, v3, card_val, e, UScalar.eq_equiv (x := a &&& b), UScalar.eq_equiv (x := t.slots),
    UScalar.eq_equiv (x := word _), card_word, UScalar.val_and, UScalar.val_or]
  split_ifs <;> simp_all [unc]
  tauto

end Refine.SeedEngine.Batch.Build.Code
