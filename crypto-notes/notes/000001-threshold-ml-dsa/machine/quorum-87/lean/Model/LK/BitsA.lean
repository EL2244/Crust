import Model.LK.Defs
/-! The pairs and candidates in use, and small facts modulo P. -/
namespace LK
open Lean.Grind MM MM.Pg Fields E2E Classical
open Sig (iv)
open Sig.Circ (numN bit)
attribute [local instance] Semiring.natCast Ring.intCast

theorem nth_spec {N : Nat} (p : Nat → Bool) {n : Nat} (hn : n < ((List.range N).filter p).length) :
    p (((List.range N).filter p).getD n 0) = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  exact (List.mem_filter.1 (List.getElem_mem hn)).2
theorem nth_inj {N : Nat} (p : Nat → Bool) {n m : Nat} (hn : n < ((List.range N).filter p).length)
    (hm : m < ((List.range N).filter p).length) (e : ((List.range N).filter p).getD n 0 = ((List.range N).filter p).getD m 0) :
    n = m := by
  have nd : ((List.range N).filter p).Nodup := List.nodup_range.filter _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hm] at e
  simp only [Option.getD_some] at e
  rw [← nd.idxOf_getElem n hn, e, nd.idxOf_getElem]

variable {zp : Nat → FP}
theorem jLt (zp : Nat → FP) (n : Nat) : jOf zp n < 6500 := pairNo_lt _ _
theorem cLt (zp : Nat → FP) (m : Nat) : cOf zp m < 92 := pick_lt _ _
theorem jOf_eq (n : Nat) : jOf zp n = ((List.range 6500).filter fun j => decide (zp (22628 + j) = 0)).getD n 0 := by
  unfold jOf pairNo; congr
theorem cOf_eq (n : Nat) : cOf zp n = ((List.range 92).filter fun j => decide (zp (38099 + j) = 1)).getD n 0 := by
  unfold cOf pick; congr
theorem KT.many' (kt : KT zp) : 3840 ≤ ((List.range 6500).filter fun j => decide (zp (22628 + j) = 0)).length := by
  have := kt.many; exact Nat.le_trans this (Nat.le_of_eq (by congr))
theorem KT.enough' (kt : KT zp) : 73 ≤ ((List.range 92).filter fun j => decide (zp (38099 + j) = 1)).length := by
  have := kt.enough; exact Nat.le_trans this (Nat.le_of_eq (by congr))
theorem jOf_zero (kt : KT zp) {n : Nat} (hn : n < 3840) : zp (22628 + jOf zp n) = 0 := by
  rw [jOf_eq]; exact of_decide_eq_true (nth_spec _ (Nat.lt_of_lt_of_le hn kt.many'))
theorem cOf_one (kt : KT zp) {n : Nat} (hn : n < 73) : zp (38099 + cOf zp n) = 1 := by
  rw [cOf_eq]; exact of_decide_eq_true (nth_spec _ (Nat.lt_of_lt_of_le hn kt.enough'))
theorem jOf_inj (kt : KT zp) {n m : Nat} (hn : n < 3840) (hm : m < 3840) (e : jOf zp n = jOf zp m) : n = m := by
  rw [jOf_eq, jOf_eq] at e; exact nth_inj _ (Nat.lt_of_lt_of_le hn kt.many') (Nat.lt_of_lt_of_le hm kt.many') e
theorem cOf_inj (kt : KT zp) {n m : Nat} (hn : n < 73) (hm : m < 73) (e : cOf zp n = cOf zp m) : n = m := by
  rw [cOf_eq, cOf_eq] at e; exact nth_inj _ (Nat.lt_of_lt_of_le hn kt.enough') (Nat.lt_of_lt_of_le hm kt.enough') e
theorem jOf_congr {zp' : Nat → FP} (h : ∀ j, j < 6500 → zp' (22628 + j) = zp (22628 + j)) : jOf zp' = jOf zp := funext fun n => by
  rw [jOf_eq, jOf_eq, List.filter_congr (q := fun j => decide (zp (22628 + j) = 0)) fun c hc => by rw [h c (List.mem_range.1 hc)]]
theorem cOf_congr {zp' : Nat → FP} (h : ∀ j, j < 92 → zp' (38099 + j) = zp (38099 + j)) : cOf zp' = cOf zp := funext fun n => by
  rw [cOf_eq, cOf_eq, List.filter_congr (q := fun j => decide (zp (38099 + j) = 1)) fun c hc => by rw [h c (List.mem_range.1 hc)]]

theorem one_ne_zero_P : (1 : FP) ≠ 0 := fun e => by
  have := congrArg Zp.val e
  rw [Zp.val_one, Zp.val_zero] at this; omega
theorem two_ne_zero_P : (2 : FP) ≠ 0 := fun e => by
  have := congrArg Zp.val e
  rw [Zp.val_lit, Zp.val_zero] at this; revert this; decide
theorem rootF {y : FP} (h : NzSquare y) : lowRoot y * lowRoot y = y ∧ lowRoot y ≠ 0 ∧ - lowRoot y ≠ lowRoot y := by
  have a := (lowRoot_spec h).1
  have b := h.1
  have c := two_ne_zero_P
  generalize lowRoot y = r at *
  refine ⟨a, by grind, by grind⟩
theorem val_natCast (a : Nat) : ((a : Nat) : FP).val = a % 16291530649 := Sig.ZP.val_natCast a
theorem natCast_val (x : FP) : ((x.val : Nat) : FP) = x := Zp.ext (by
  rw [val_natCast]; exact Nat.mod_eq_of_lt x.val_lt)
theorem natCast_inj {a b : Nat} (ha : a < 16291530649) (hb : b < 16291530649) (h : (a : FP) = (b : FP)) : a = b := by
  have := congrArg Zp.val h
  rwa [val_natCast, val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem numN_val (x : FP) {b : Nat → Bool} (h : ∀ j, j < 34 → b j = x.val.testBit j) : numN b 34 = x.val := by
  rw [Sig.Circ.numN_congr h, Sig.Circ.numN_testBit]
  have : x.val < 16291530649 := x.val_lt
  exact Nat.mod_eq_of_lt (by omega)
theorem bit_zero {a : Bool} (h : (bit a : FP) = 0) : a = false := by
  cases a
  · rfl
  · exact absurd ((Sig.Circ.iv_pos rfl).symm.trans h) one_ne_zero_P
theorem five_bits : ∀ x : Fin 5, five (bit5 x 0) (bit5 x 1) (bit5 x 2) = x ∧
    (0 : FP) = bit (bit5 x 2) * (bit (bit5 x 0) + bit (bit5 x 1)) := by decide +kernel
theorem five_inj : ∀ a0 a1 a2 c0 c1 c2 : Bool, (bit a2 * (bit a0 + bit a1) : FP) = 0 → (bit c2 * (bit c0 + bit c1) : FP) = 0 →
    five a0 a1 a2 = five c0 c1 c2 → a0 = c0 ∧ a1 = c1 ∧ a2 = c2 := by decide +kernel
theorem keyI_congr {tr tr' : Nat → Fin 5} (h : ∀ j, j < 3840 → tr j = tr' j) : keyI tr = keyI tr' := funext fun n => by
  unfold keyI; split
  · rw [h _ (by omega)]
  · rfl
end LK
