import NistP.Vartime.Recode.Order
/-! # The check on words accepts every list that is right and within bounds -/
namespace NistP.Vartime.Recode
open Isa NistP.Shell Finset
open private or_zero_iff mask_eq_zero and_mask pos_toNat table_toNat digit_toNat slotSum total_eq abs_slotSum halfWord_lt sum_halfWord
  sum_slotSum from NistP.Protocol.SlotCheck

variable {c : SlotParams} {k : ℕ → W} {widths signs : W}

theorem carryChain_zero {total part : ℕ → W} {T : ℕ → ℤ} (hT : ∀ j, total j = BitVec.ofInt 64 (T j) ∧ |T j| ≤ 2 ^ 61)
    (hp : ∀ j, (part j).toNat < 2 ^ 32) (len j : ℕ) {cy : ℤ} (hc : |cy| ≤ 2 ^ 32)
    (h : cy + ∑ i ∈ range len, (T (j + i) - (part (j + i)).toNat) * 2 ^ (32 * i) = 0) :
    carryChain total part len j (BitVec.ofInt 64 cy) = 0 := by
  induction len generalizing j cy with
  | zero =>
    obtain rfl : cy = 0 := by simpa using h
    rfl
  | succ len ih =>
    obtain ⟨h1, h2⟩ := hT j
    have h3 := hp j
    have hx : total j - part j + BitVec.ofInt 64 cy = BitVec.ofInt 64 (T j - (part j).toNat + cy) := by
      rw [BitVec.ofInt_add, sub_eq_add_neg (T j), BitVec.ofInt_add, BitVec.ofInt_neg, h1,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
    have e : ∑ i ∈ range len, (T (j + (i + 1)) - (part (j + (i + 1))).toNat) * 2 ^ (32 * (i + 1)) =
        2 ^ 32 * ∑ i ∈ range len, (T (j + 1 + i) - (part (j + 1 + i)).toNat) * 2 ^ (32 * i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show j + (i + 1) = j + 1 + i by omega]; ring
    rw [sum_range_succ', e] at h
    simp only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one] at h
    simp only [carryChain, hx, or_zero_iff]
    generalize hX : T j - (part j).toNat + cy = X
    rw [abs_le] at h2 hc
    have hi : (BitVec.ofInt 64 X).toInt = X := by rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    have hs : (BitVec.ofInt 64 X).sshiftRight 32 = BitVec.ofInt 64 (X / 2 ^ 32) := by
      rw [← BitVec.ofInt_toInt (x := BitVec.sshiftRight _ _), BitVec.toInt_sshiftRight, hi, Int.shiftRight_eq_div_pow]
      rfl
    refine ⟨BitVec.eq_of_toNat_eq ?_, hs ▸ ih (j + 1) (by rw [abs_le]; omega) (by omega)⟩
    rw [and_mask _ 32 _ (by decide), BitVec.toNat_ofInt]
    change _ = 0
    omega

/-- What one word has to meet, after the position `last`. -/
theorem bad_zero (l : List W) (s : SlotState) (h0 : s.bad = 0)
    (hw : ∀ w ∈ l, w &&& ~~~0x301ffffff = 0 ∧ 2 * (PosStep.ofWord w.toNat).index + 1 <
      2 ^ ((widthOf widths (PosStep.ofWord w.toNat).table - 1).toNat % 64))
    (up : (s.last.toNat :: l.map fun w => (PosStep.ofWord w.toNat).pos).Pairwise (· ≤ ·)) {b : ℕ} (hb : s.last.toNat ≤ b)
    (top : ∀ w ∈ l, (PosStep.ofWord w.toNat).pos ≤ b) :
    (l.foldl (slotStep c widths signs) s).bad = 0 ∧ (l.foldl (slotStep c widths signs) s).last.toNat ≤ b := by
  induction l generalizing s with
  | nil => exact ⟨h0, hb⟩
  | cons w l ih =>
    obtain ⟨⟨a, d⟩, hw⟩ := List.forall_mem_cons.1 hw
    obtain ⟨t, top⟩ := List.forall_mem_cons.1 top
    have hl : (slotStep c widths signs s w).last.toNat = (PosStep.ofWord w.toNat).pos := pos_toNat w
    rw [List.foldl_cons]
    refine ih _ ?_ hw (hl ▸ up.of_cons) (hl ▸ t) top
    simp only [slotStep, or_zero_iff, mask_eq_zero]
    refine ⟨⟨⟨h0, a⟩, ?_⟩, BitVec.eq_of_toNat_eq ?_⟩
    · rw [BitVec.ult, pos_toNat, decide_eq_false_iff_not]
      exact Nat.not_lt.2 (List.rel_of_pairwise_cons up List.mem_cons_self)
    · rw [BitVec.toNat_ushiftRight, digit_toNat, table_toNat, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt d

theorem fold_zero {f : ℕ → W} (l : List ℕ) (h : ∀ t ∈ l, f t = 0) : l.foldl (fun a t => a ||| f t) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a, h⟩ := List.forall_mem_cons.1 h
    rw [List.foldl_cons, a]; exact ih h

/-- STATUS: For constants that meet its side conditions, the check on 64-bit words accepts a list of 1 to `most` words without spare bits,
with positions that don't fall and are at most `bits`, digits below `2 ^ ((width - 1) mod 64)`, and sums that are the signed numbers of
the rows. -/
theorem slotCheck_of (hc : c.Ok) {rows : List ℕ} {steps : List W} {count : W} (h1 : count ≠ 0) (hm : count.toNat ≤ c.most)
    (hw : ∀ w ∈ steps.take count.toNat, w &&& ~~~0x301ffffff = 0)
    (hd : ∀ s ∈ stepsOf steps count, s.pos ≤ c.bits ∧ 2 * s.index + 1 < 2 ^ ((widthOf widths s.table - 1).toNat % 64))
    (up : (stepsOf steps count).Pairwise fun a b => a.pos ≤ b.pos)
    (hv : ∀ t ∈ rows, tableValue (stepsOf steps count) t = signOf signs t * wordsValue k c.W (t * c.stride)) :
    slotCheck c rows steps count k widths signs = true := by
  obtain ⟨⟨e, he⟩, hu, hq, hb⟩ := hc
  simp only [slotCheck, beq_iff_eq, Nat.min_eq_left hm]
  rw [stepsOf] at hd up hv
  have len : (steps.take count.toNat).length ≤ 2 ^ 21 := by simp; omega
  generalize steps.take count.toNat = l at *
  obtain ⟨a, b⟩ := bad_zero (c := c) (widths := widths) (signs := signs) l
    ⟨mask (count == 0) ||| mask ((BitVec.ofNat 64 c.most).ult count), 0, fun _ => 0⟩
    (by
      simp only [or_zero_iff, mask_eq_zero, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
      exact ⟨by simpa using h1, by omega⟩)
    (fun w m => ⟨hw w m, (hd _ (List.mem_map_of_mem m)).2⟩)
    (List.pairwise_cons.2 ⟨fun _ _ => Nat.zero_le _, by rw [List.pairwise_map] at up ⊢; exact up⟩) (Nat.zero_le c.bits)
    fun w m => (hd _ (List.mem_map_of_mem m)).1
  rw [a, show mask ((BitVec.ofNat 64 c.bits).ult _) = 0 from mask_eq_zero.2 (by
    rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, decide_eq_false_iff_not]; omega)]
  refine fold_zero rows fun t ht => carryChain_zero (cy := 0)
    (T := fun j => slotSum c signs (l.map fun w => .ofWord w.toNat) (t * c.slots + j))
    (fun j => ⟨by rw [total_eq]; simp, (abs_slotSum _ _).trans (by omega)⟩) (halfWord_lt k t) c.used 0 (by decide) ?_
  simp only [zero_add, sub_mul, sum_sub_distrib]
  rw [sum_slotSum he hu t _ fun s hs => by have := (hd s hs).1; unfold SlotParams.used; omega, hv t ht]
  have := congrArg (Nat.cast (R := ℤ)) (sum_halfWord (c := c) k t (len := c.used) (Nat.le_max_right _ _))
  push_cast at this
  rw [this, signOf]
  split <;> ring

theorem unkey_toNat {s : PosStep} (h : Fits s) :
    (unkey (keyed s)).toNat = s.table * 2 ^ 32 + s.neg.toNat * 2 ^ 24 + s.index * 2 ^ 16 + s.pos := by
  have e : (keyed s &&& 0x3ffff0000).toNat = (keyed s).toNat / 2 ^ 16 % 2 ^ 18 * 2 ^ 16 := by
    rw [BitVec.toNat_and]
    change _ &&& (2 ^ 18 - 1) * 2 ^ 16 = _
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h : 16 ≤ j <;> simp [h, Bool.and_comm]
  have := Bool.toNat_le s.neg
  rw [unkey, BitVec.toNat_or, e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, keyed_toNat h, Nat.or_comm, Nat.mul_comm _ (2 ^ 16)]
  obtain ⟨_, _, _⟩ := h
  rw [← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem unkey_keyed {s : PosStep} (h : Fits s) :
    PosStep.ofWord (unkey (keyed s)).toNat = s ∧ unkey (keyed s) &&& ~~~0x301ffffff = 0 := by
  have e := unkey_toNat h
  obtain ⟨p, t, i, n⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at e h1 h2 h3
  generalize unkey _ = w at e ⊢
  constructor
  · simp only [PosStep.ofWord, e, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, PosStep.mk.injEq]
    cases n <;> simp <;> omega
  · have := Bool.toNat_le n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show w.toNat = 2 ^ 32 * t + (n.toNat * 2 ^ 24 + i * 2 ^ 16 + p) by omega]
    generalize hr : n.toNat * 2 ^ 24 + i * 2 ^ 16 + p = r
    have hr : r < 2 ^ 25 := by omega
    change _ &&& 2 ^ 32 * (2 ^ 32 - 4) + 2 ^ 25 * (2 ^ 7 - 1) = 0
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by decide), Nat.zero_testBit]
    split
    · rw [Nat.testBit_two_pow_mul]
      by_cases h : 25 ≤ j
      · simp [Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) h))]
      · simp [h]
    · rw [← Nat.testBit_and]
      interval_cases t <;> exact Nat.zero_testBit _

/-- The words of the planned steps read as these steps, and pass the check unless there are none. -/
theorem passes (hc : Ours c) {rows : List ℕ} (hr : rows = [0, 2] ∨ rows = [0, 1, 2, 3]) (h : Suits c rows k widths) {steps : List W} {count : W}
    (hl : c.most ≤ steps.length) (hn : count.toNat = (planned c rows k widths signs).length) (hm : count.toNat ≤ c.most)
    (hs : ∀ i < count.toNat, steps.getD i 0 = unkey (keyed ((planned c rows k widths signs).getD i default))) :
    stepsOf steps count = planned c rows k widths signs ∧ (count ≠ 0 → slotCheck c rows steps count k widths signs = true) := by
  obtain ⟨o, p⟩ := planned_ordered (signs := signs) hc h
  have e : steps.take count.toNat = (planned c rows k widths signs).map fun s => unkey (keyed s) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have hi : i < count.toNat := by simp at h2; omega
    have := hs i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have e' : stepsOf steps count = planned c rows k widths signs := by
    rw [stepsOf, e, List.map_map]
    exact (List.map_congr_left fun s m => (unkey_keyed (o.1 s m)).1).trans (List.map_id _)
  refine ⟨e', fun h1 => slotCheck_of (hc.elim (· ▸ slots_ok.1) (· ▸ slots_ok.2)) h1 hm (fun w m => ?_) (fun s m => ?_) ?_ fun t ht => ?_⟩
  · rw [e] at m
    obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m
    exact (unkey_keyed (o.1 s ms)).2
  · obtain ⟨t, ht, hr, m⟩ := rowsOf_mem (p.symm.subset (e' ▸ m))
    have r := Suits.row h ht hr
    obtain ⟨rfl, a, b⟩ := rowSteps_fits hc r s m
    have ⟨w5, w10⟩ := r.2.2
    have : (widthOf widths s.table - 1).toNat % 64 = (widthOf widths s.table).toNat - 2 + 1 := by
      rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + _) % _ % _ = _; omega
    exact ⟨a, by rw [this, pow_succ]; omega⟩
  · rw [e', planned_eq]
    exact (List.pairwise_mergeSort (fun a b c => by simp; omega) (fun a b => by simp; omega) _).imp of_decide_eq_true
  · have t4 : t < 4 := by rcases hr with rfl | rfl <;> simp at ht <;> omega
    have g {α : Type} (f : ℕ → α) (d : α) {t} (ht : t < 4) : ((List.range 4).map f).getD t d = f t := by simp [List.getD_eq_getElem?_getD, ht]
    have := checkSteps_recode (ws := (List.range 4).map fun t => (widthOf widths t).toNat)
      (ks := (List.range 4).map (tableScalar c rows k signs)) (by simp)
      (fun t ht => by
        rw [List.length_map, List.length_range] at ht
        rw [g _ _ ht, g _ _ ht, tableScalar]
        split
        · exact .inl (by have := (Suits.row h ht ‹_›).2.2.1; omega)
        · exact .inr rfl)
    simp only [checkSteps, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, List.length_map, List.length_range] at this
    rw [e', planned, this.2 t t4, g _ _ t4, tableScalar, ite_eq_left ht]

end NistP.Vartime.Recode
