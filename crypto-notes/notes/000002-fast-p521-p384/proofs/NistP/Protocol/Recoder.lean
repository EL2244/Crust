import NistP.Protocol.RecoderExec
import NistP.Protocol.Digits
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# The recoder passes the check

No verdict rests on the recoder. This file shows that the check on integers accepts the windows of
any scalars. Code bounds the number of steps besides, and refuses the empty list; such cases go to
the complete sum.
-/
namespace NistP.Vartime

private theorem tableValue_cons (s : PosStep) (l : List PosStep) (t : ℕ) :
    tableValue (s :: l) t = (if s.table = t then s.digit * 2 ^ s.pos else 0) + tableValue l t := rfl

theorem boothSteps_zero (w table : ℕ) (neg : Bool) (p : ℕ) : boothSteps w table neg p 0 = [] := by
  rw [boothSteps, ite_eq_left (.inl rfl)]

theorem boothSteps_step {w : ℕ} (hw : 1 ≤ w) (table : ℕ) (neg : Bool) (p x : ℕ) : boothSteps w table neg p x =
    if x % 2 = x / 2 % 2 then boothSteps w table neg (p + 1) (x / 2) else
      ⟨p, table, (windowDigit w x).natAbs / 2, decide (windowDigit w x < 0) != neg⟩ :: boothSteps w table neg (p + w) (x / 2 ^ w) := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · simp [boothSteps_zero]
  · rw [boothSteps, ite_eq_right (by omega)]

theorem boothSteps_spec {w : ℕ} (hw : 2 ≤ w) (table : ℕ) (neg : Bool) {p x : ℕ} :
    (∀ s ∈ boothSteps w table neg p x, s.table = table ∧ s.index < 2 ^ (w - 2)) ∧
    ∀ t, tableValue (boothSteps w table neg p x) t =
      if table = t then (if neg then -1 else 1) * 2 ^ p * (boothRest x : ℤ) else 0 := by
  induction x using Nat.strong_induction_on generalizing p with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [boothSteps_zero, tableValue, boothRest]
    rw [boothSteps_step (by omega)]
    split
    · obtain ⟨h1, h2⟩ := ih (p := p + 1) (x / 2) (by omega)
      refine ⟨h1, fun t => ?_⟩
      have : boothRest x = 2 * boothRest (x / 2) := by simp only [boothRest]; omega
      rw [h2, this]; push_cast; ring_nf
    · obtain ⟨h1, h2⟩ := ih (p := p + w) (x / 2 ^ w) (Nat.div_lt_self hx (Nat.one_lt_two_pow (by omega)))
      obtain ⟨h3, h4⟩ := windowDigit_spec (by omega : 1 ≤ w) x
      have h5 := h4.2 ‹_›
      have h6 : (2 : ℤ) ^ (w - 1) = 2 * (2 ^ (w - 2) : ℕ) := by
        push_cast; rw [← pow_succ']; congr 1; omega
      rw [h6, abs_le] at h3
      refine ⟨List.forall_mem_cons.2 ⟨⟨rfl, by simp only; omega⟩, h1⟩, fun t => ?_⟩
      rw [tableValue_cons, h2, boothRest_step w x]
      have hd : PosStep.digit ⟨p, table, (windowDigit w x).natAbs / 2,
          decide (windowDigit w x < 0) != neg⟩ = (if neg then -1 else 1) * windowDigit w x := by
        generalize windowDigit w x = d at h5 ⊢
        by_cases h : d < 0 <;> cases neg <;>
          simp only [PosStep.digit, h, decide_true, decide_false, bne_self_eq_false, Bool.bne_true,
            Bool.bne_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
      rw [hd]
      by_cases e : table = t <;> simp only [e, ite_true, ite_false] <;> ring

private theorem rising_of_pairwise : ∀ {l : List PosStep},
    l.Pairwise (fun a b => decide (a.pos ≤ b.pos) = true) → rising l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: r, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp [rising, rising_of_pairwise h2, of_decide_eq_true (h1 b (by simp))]

private theorem boothSteps_spec' {w : ℕ} (table : ℕ) (neg : Bool) {p x : ℕ} (hw : 2 ≤ w ∨ x = 0) :
    (∀ s ∈ boothSteps w table neg p x, s.table = table ∧ s.index < 2 ^ (w - 1) / 2) ∧
    ∀ t, tableValue (boothSteps w table neg p x) t =
      if table = t then (if neg then -1 else 1) * 2 ^ p * (boothRest x : ℤ) else 0 := by
  rcases hw with hw | rfl
  · have : 2 ^ (w - 1) / 2 = 2 ^ (w - 2) := by
      rw [show w - 1 = w - 2 + 1 by omega, pow_succ]; omega
    rw [this]
    exact boothSteps_spec hw table neg
  · simp [boothSteps_zero, tableValue, boothRest]

/-- STATUS: For all scalars and window widths `w_t ≥ 2` (any width for a scalar that
is zero), the merged sliding Booth windows pass the check on integers with tables of `2^(w_t - 1) / 2`
odd multiples. -/
theorem checkSteps_recode {ws : List ℕ} {ks : List ℤ} (hl : ws.length = ks.length)
    (hw : ∀ t < ks.length, 2 ≤ ws.getD t 0 ∨ ks.getD t 0 = 0) :
    checkSteps (ws.map fun w => 2 ^ (w - 1) / 2) ks (recode ws ks) := by
  have spec := fun t (ht : t < ks.length) => boothSteps_spec' (w := ws.getD t 0) t (ks.getD t 0 < 0)
    (p := 0) (x := 2 * (ks.getD t 0).natAbs)
    ((hw t ht).imp_right fun h => by rw [h]; rfl)
  simp only [checkSteps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, List.length_map]
  refine ⟨⟨⟨hl, rising_of_pairwise (List.pairwise_mergeSort (fun a b c => by simp; omega)
    (fun a b => by simp; omega) _)⟩, fun s hs => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 (List.mem_mergeSort.1 hs)
    have ht := List.mem_range.1 ht
    obtain ⟨h1, h2⟩ := (spec t ht).1 s hs
    rw [h1]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ ht)] using h2
  · rw [recode, tableValue, ((List.mergeSort_perm _ _).map _).sum_eq, List.map_flatMap,
      List.flatMap, List.sum_flatten, List.map_map, List.map_congr_left
        (g := fun j => if j = t then ks.getD t 0 else 0) fun j hj => ?_]
    · have := Finset.sum_ite_eq' (Finset.range ks.length) t fun _ => ks.getD t 0
      rw [ite_eq_left (Finset.mem_range.2 ht)] at this
      exact this
    · refine ((spec j (List.mem_range.1 hj)).2 t).trans ?_
      split
      · subst j
        have : boothRest (2 * (ks.getD t 0).natAbs) = (ks.getD t 0).natAbs := by simp [boothRest]
        rw [this]
        generalize ks.getD t 0 = k
        by_cases h : k < 0 <;>
          simp only [h, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega
      · rfl

/-- STATUS: A list that passes the check on integers for scalars that are not all zero is not empty. -/
theorem ne_nil_of_checkSteps {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (h : checkSteps sizes ks steps) {t : ℕ} (ht : t < ks.length) (hk : ks.getD t 0 ≠ 0) :
    steps ≠ [] := by
  rintro rfl
  simp only [checkSteps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact hk (h.2 t ht).symm

private theorem boothSteps_bounds {w : ℕ} (hw : 1 ≤ w) (table : ℕ) (neg : Bool) (p x : ℕ)
    {L : ℕ} (hx : x < 2 ^ L) :
    (∀ s ∈ boothSteps w table neg p x, s.pos < p + L) ∧
      (boothSteps w table neg p x).length * w < L + w := by
  induction x using Nat.strong_induction_on generalizing p L with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · simp [boothSteps_zero]; omega
    cases L with
    | zero =>
      omega
    | succ L =>
      rw [boothSteps_step hw]
      split
      · obtain ⟨h1, h2⟩ := ih (x / 2) (by omega) (p + 1) (L := L) (by rw [pow_succ] at hx; omega)
        exact ⟨fun s hs => by have := h1 s hs; omega, by omega⟩
      · by_cases hL : w ≤ L + 1
        · obtain ⟨h1, h2⟩ := ih (x / 2 ^ w) (Nat.div_lt_self h0 (Nat.one_lt_two_pow (by omega))) (p + w) (L := L + 1 - w) (by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hL]; exact hx)
          refine ⟨List.forall_mem_cons.2 ⟨by simp, fun s hs => by have := h1 s hs; omega⟩, ?_⟩
          rw [List.length_cons, Nat.succ_mul]; omega
        · have : x / 2 ^ w = 0 := Nat.div_eq_of_lt
            (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [this, boothSteps_zero]

/-- STATUS: The windows of `w` bit positions of a scalar below `2^len` begin at positions of at most `len`, and
there are at most `len / w + 1` of them. -/
theorem boothSteps_length {w len k : ℕ} (hw : 1 ≤ w) (hk : k < 2 ^ len) (table : ℕ) (neg : Bool) :
    (∀ s ∈ boothSteps w table neg 0 (2 * k), s.pos ≤ len) ∧
      (boothSteps w table neg 0 (2 * k)).length ≤ len / w + 1 := by
  obtain ⟨h1, h2⟩ := boothSteps_bounds hw table neg 0 (2 * k) (L := len + 1)
    (by rw [pow_succ]; omega)
  refine ⟨fun s hs => by have := h1 s hs; omega, ?_⟩
  rw [← Nat.add_div_right _ hw, Nat.le_div_iff_mul_le hw]; omega

end NistP.Vartime
