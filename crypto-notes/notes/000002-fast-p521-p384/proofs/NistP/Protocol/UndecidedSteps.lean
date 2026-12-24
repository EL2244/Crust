import NistP.Protocol.UndecidedCount
import NistP.Protocol.Exceptional
import NistP.Protocol.Recoder

/-!
# Lists of steps seldom meet an exceptional addition

If the steps of each table have different positions, an exceptional addition is a relation whose coefficients are near
the scalars divided by a power of two, and one of them is odd. If steps of one position are ordered by their tables, the
first point is added last. Where the target is the second point, and the first number is odd or the second even, this
keeps the accumulator of a true equation from passing through zero at the end. The check of the steps does not ask for
this order; the lists of `recode` have it.
-/
namespace NistP.Vartime
open Finset Curve

/-- Steps rise by position, and by table within a position. -/
def Tidy (steps : List PosStep) : Prop :=
  steps.Pairwise fun a b => a.pos < b.pos ∨ a.pos = b.pos ∧ a.table < b.table

/-! ## The recoder -/

private theorem booth_rises {w : ℕ} (hw : 1 ≤ w) (t : ℕ) (neg : Bool) (p x : ℕ) :
    (∀ s ∈ boothSteps w t neg p x, p ≤ s.pos ∧ s.table = t) ∧
      (boothSteps w t neg p x).Pairwise fun a b => a.pos < b.pos := by
  fun_induction boothSteps w t neg p x with
  | case1 => simp
  | case2 p x _ _ ih => exact ⟨fun s hs => (ih.1 s hs).imp_left (by omega), ih.2⟩
  | case3 p x _ _ d ih =>
    refine ⟨List.forall_mem_cons.2 ⟨⟨le_rfl, rfl⟩, fun s hs => (ih.1 s hs).imp_left (by omega)⟩, List.pairwise_cons.2 ⟨fun s hs => ?_, ih.2⟩⟩
    have := (ih.1 s hs).1
    simp only; omega

private theorem pair_or {α : Type} {a b : α} (h : a ≠ b) {l : List α} (ha : a ∈ l) (hb : b ∈ l) :
    List.Sublist [a, b] l ∨ List.Sublist [b, a] l := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    · exact absurd (e.trans e'.symm) h
    · exact .inl (e ▸ (List.singleton_sublist.2 hb').cons_cons _)
    · exact .inr (e' ▸ (List.singleton_sublist.2 ha').cons_cons _)
    · exact (ih ha' hb').imp (·.cons _) (·.cons _)

private theorem not_both {α : Type} {a b : α} {l : List α} (h : l.Nodup) (h1 : List.Sublist [a, b] l)
    (h2 : List.Sublist [b, a] l) : False := by
  induction l with
  | nil => cases h1
  | cons c l ih =>
    obtain ⟨hc, h⟩ := List.nodup_cons.1 h
    cases h1 with
    | cons _ h1 =>
      cases h2 with
      | cons _ h2 => exact ih h h1 h2
      | cons_cons _ h2 => exact hc (h1.subset (by simp))
    | cons_cons _ h1 =>
      cases h2 with
      | cons _ h2 => exact hc (h2.subset (by simp))
      | cons_cons _ h2 => exact hc (h1.subset (by simp))

theorem recode_tidy {ws : List ℕ} {ks : List ℤ} (hw : ∀ t < ks.length, 1 ≤ ws.getD t 0) :
    Tidy (recode ws ks) := by
  unfold recode
  generalize hL : List.flatMap _ _ = L
  have h0 : L.Pairwise fun a b => a.table < b.table ∨ a.table = b.table ∧ a.pos < b.pos := by
    rw [← hL, List.pairwise_flatMap]
    refine ⟨fun t ht => ?_, List.pairwise_lt_range.imp_of_mem fun {t t'} ht ht' h x hx y hy => ?_⟩
    · have := booth_rises (hw t (List.mem_range.1 ht)) t (ks.getD t 0 < 0) 0 (2 * (ks.getD t 0).natAbs)
      exact this.2.imp_of_mem fun ha hb h => .inr ⟨(this.1 _ ha).2.trans (this.1 _ hb).2.symm, h⟩
    · rw [((booth_rises (hw t (List.mem_range.1 ht)) _ _ _ _).1 x hx).2,
        ((booth_rises (hw t' (List.mem_range.1 ht')) _ _ _ _).1 y hy).2]
      exact .inl h
  have tr : ∀ a b c : PosStep, decide (a.pos ≤ b.pos) = true → decide (b.pos ≤ c.pos) = true →
      decide (a.pos ≤ c.pos) = true := fun a b c => by simp; omega
  have tot : ∀ a b : PosStep, (decide (a.pos ≤ b.pos) || decide (b.pos ≤ a.pos)) = true := fun a b => by simp; omega
  have nd : (L.mergeSort fun a b => a.pos ≤ b.pos).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (h0.imp fun h e => by subst e; omega)
  refine List.pairwise_iff_forall_sublist.2 fun {a b} hab => ?_
  have h1 := of_decide_eq_true (List.pairwise_iff_forall_sublist.1 (List.pairwise_mergeSort tr tot L) hab)
  rcases h1.lt_or_eq with h1 | h1
  · exact .inl h1
  rcases pair_or (List.pairwise_iff_forall_sublist.1 nd hab) (List.mem_mergeSort.1 (hab.subset (by simp)))
    (List.mem_mergeSort.1 (hab.subset (by simp))) with h | h
  · have := List.pairwise_iff_forall_sublist.1 h0 h
    omega
  · exact (not_both nd hab (List.pair_sublist_mergeSort tr tot (decide_eq_true h1.ge) h)).elim

open private boothSteps_bounds from NistP.Protocol.Recoder in
/-- Positions and numbers of the steps for four scalars below `2^(L t)`. -/
theorem recode_bounds {w L : ℕ → ℕ} {k : ℕ → ℤ} (hw : ∀ t < 4, 1 ≤ w t)
    (hk : ∀ t < 4, (k t).natAbs < 2 ^ L t) :
    let steps := recode [w 0, w 1, w 2, w 3] [k 0, k 1, k 2, k 3]
    (∀ s ∈ steps, s.pos ≤ L s.table ∧ s.table < 4) ∧
      steps.length ≤ (L 0 + w 0) / w 0 + (L 1 + w 1) / w 1 + ((L 2 + w 2) / w 2 + (L 3 + w 3) / w 3) ∧
      (steps.map (·.table / 2)).sum ≤ (L 2 + w 2) / w 2 + (L 3 + w 3) / w 3 := by
  have b (t) (ht : t < 4) := boothSteps_bounds (hw t ht) t (k t < 0) 0 (2 * (k t).natAbs) (L := L t + 1)
    (by have := hk t ht; rw [pow_succ]; omega)
  have r (t) (ht : t < 4) := (booth_rises (hw t ht) t (k t < 0) 0 (2 * (k t).natAbs)).1
  have c (t) (ht : t < 4) : (boothSteps (w t) t (k t < 0) 0 (2 * (k t).natAbs)).length ≤
      (L t + w t) / w t := (Nat.le_div_iff_mul_le (hw t ht)).2 (by have := (b t ht).2; omega)
  have d (t) (ht : t < 4) : ((boothSteps (w t) t (k t < 0) 0 (2 * (k t).natAbs)).map (·.table / 2)).sum =
      (boothSteps (w t) t (k t < 0) 0 (2 * (k t).natAbs)).length * (t / 2) := by
    rw [List.map_congr_left (g := fun _ => t / 2) fun s hs => by rw [(r t ht s hs).2]]; simp
  have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega); have c3 := c 3 (by omega)
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 (List.mem_mergeSort.1 hs)
    have ht : t < 4 := List.mem_range.1 ht
    have : s ∈ boothSteps (w t) t (k t < 0) 0 (2 * (k t).natAbs) := by interval_cases t <;> exact hs
    rw [(r t ht s this).2]
    exact ⟨by have := (b t ht).1 s this; omega, ht⟩
  · simp only [recode, List.length_mergeSort, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.getD_cons_zero, List.getD_cons_succ]
    omega
  · rw [recode, ((List.mergeSort_perm _ _).map _).sum_eq]
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.sum_append, List.getD_cons_zero, List.getD_cons_succ, d 0 (by omega), d 1 (by omega), d 2 (by omega),
      d 3 (by omega)]
    omega

/-! ## The relation of an addition -/
section
variable {A : Type*} [AddCommGroup A] {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}

/-- The digit of entry `l` for table `t`. -/
private def coef (steps : List PosStep) (l t : ℕ) : ℤ :=
  if (steps.getD l default).table = t then (steps.getD l default).digit else 0

/-- The coefficient of table `t` in the accumulator before entry `j` plus `σ` times the operands `i` to `j`. -/
def relCoeff (steps : List PosStep) (i j : ℕ) (σ : ℤ) (t : ℕ) : ℤ :=
  ∑ l ∈ Ioo j steps.length, 2 ^ ((steps.getD l default).pos - (steps.getD j default).pos) * coef steps l t +
    σ * ∑ l ∈ Icc i j, coef steps l t

private theorem getD_mem {i : ℕ} (hi : i < steps.length) : steps.getD i default ∈ steps := by simp [hi]

private theorem Tidy.lt (h : Tidy steps) {i j : ℕ} (hij : i < j) (hj : j < steps.length) :
    (steps.getD i default).pos < (steps.getD j default).pos ∨ (steps.getD i default).pos = (steps.getD j default).pos ∧
      (steps.getD i default).table < (steps.getD j default).table := by
  have := List.pairwise_iff_getElem.1 h i j (by omega) hj hij
  simpa [hj, hij.trans hj] using this

private theorem Tidy.le (h : Tidy steps) {i j : ℕ} (hij : i ≤ j) (hj : j < steps.length) :
    (steps.getD i default).pos ≤ (steps.getD j default).pos := by
  rcases hij.lt_or_eq with hij | rfl
  · have := h.lt hij hj; omega
  · exact le_rfl

private theorem digit_odd (s : PosStep) : s.digit % 2 = 1 := by unfold PosStep.digit; split <;> omega

private theorem value_eq (hs : checkSteps sizes ks steps) {t : ℕ} (ht : t < ks.length) :
    ks.getD t 0 = ∑ l ∈ range steps.length, coef steps l t * 2 ^ (steps.getD l default).pos := by
  simp only [checkSteps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs
  rw [← hs.2 t ht, tableValue]
  clear hs
  induction steps with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; simp [coef]

private theorem coef_le (hs : checkSteps sizes ks steps) {l : ℕ} (hl : l < steps.length) (t : ℕ) :
    |coef steps l t| ≤ 2 * sizes.getD t 0 := by
  simp only [checkSteps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have := hs.1.2 _ (getD_mem hl)
  unfold coef PosStep.digit
  split
  · subst t; rw [abs_le]; split <;> omega
  · simp

private theorem operand_eq (hs : checkSteps sizes ks steps) (P : ℕ → A) {l : ℕ} (hl : l < steps.length) :
    (steps.getD l default).operand P = ∑ t ∈ range ks.length, coef steps l t • P t := by
  have := ((runSteps_of_check hs (by rintro rfl; simp at hl) P).1 _ (getD_mem hl)).1
  simp only [coef, ite_smul, zero_smul]
  rw [sum_ite_eq, ite_eq_left (mem_range.2 this), PosStep.operand]

theorem relCoeff_sum (hs : checkSteps sizes ks steps) (P : ℕ → A) {i j : ℕ} (hj : j < steps.length) (σ : ℤ) :
    ∑ t ∈ range ks.length, relCoeff steps i j σ t • P t =
      accBefore P steps j + σ • ∑ l ∈ Icc i j, (steps.getD l default).operand P := by
  simp only [relCoeff, add_smul, sum_add_distrib, mul_smul, sum_smul, ← smul_sum]
  rw [sum_comm, sum_comm (s := range _), accBefore]
  congr 1
  · exact sum_congr rfl fun l hl => by rw [operand_eq hs P (mem_Ioo.1 hl).2, smul_sum]
  · exact congrArg _ (sum_congr rfl fun l hl => (operand_eq hs P ((mem_Icc.1 hl).2.trans_lt hj)).symm)

variable (hs : checkSteps sizes ks steps) (ht : Tidy steps) {i j : ℕ} (hij : i ≤ j) (hj : j < steps.length)
  (hp : (steps.getD i default).pos = (steps.getD j default).pos)
include hs ht hij hj hp

private theorem rest_eq (σ : ℤ) {t : ℕ} (h : t < ks.length) :
    ks.getD t 0 - 2 ^ (steps.getD j default).pos * relCoeff steps i j σ t =
      ∑ l ∈ range (j + 1), (if l < i then 1 else 1 - σ) * (coef steps l t * 2 ^ (steps.getD l default).pos) := by
  have e1 : range steps.length = range (j + 1) ∪ Ioo j steps.length := by
    ext l; simp only [mem_range, mem_union, mem_Ioo]; omega
  have e2 : range (j + 1) = range i ∪ Icc i j := by
    ext l; simp only [mem_range, mem_union, mem_Icc]; omega
  have d2 : Disjoint (range i) (Icc i j) := disjoint_left.2 fun l a b => by
    simp only [mem_range, mem_Icc] at a b; omega
  have a1 : 2 ^ (steps.getD j default).pos * ∑ l ∈ Ioo j steps.length,
      2 ^ ((steps.getD l default).pos - (steps.getD j default).pos) * coef steps l t =
      ∑ l ∈ Ioo j steps.length, coef steps l t * 2 ^ (steps.getD l default).pos := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_Ioo.1 hl
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (ht.le hl.1.le hl.2), mul_comm]
  have a2 : 2 ^ (steps.getD j default).pos * ∑ l ∈ Icc i j, coef steps l t =
      ∑ l ∈ Icc i j, coef steps l t * 2 ^ (steps.getD l default).pos := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl := mem_Icc.1 hl
    rw [le_antisymm (ht.le hl.2 hj) (hp ▸ ht.le hl.1 (by omega)), mul_comm]
  have a3 : ∑ l ∈ range i, (if l < i then 1 else 1 - σ) * (coef steps l t * 2 ^ (steps.getD l default).pos) =
      ∑ l ∈ range i, coef steps l t * 2 ^ (steps.getD l default).pos :=
    sum_congr rfl fun l hl => by rw [ite_eq_left (mem_range.1 hl), one_mul]
  have a4 : ∑ l ∈ Icc i j, (if l < i then 1 else 1 - σ) * (coef steps l t * 2 ^ (steps.getD l default).pos) =
      (1 - σ) * ∑ l ∈ Icc i j, coef steps l t * 2 ^ (steps.getD l default).pos := by
    rw [mul_sum]
    exact sum_congr rfl fun l hl => by rw [ite_eq_right (not_lt.2 (mem_Icc.1 hl).1)]
  rw [value_eq hs h, e1, sum_union (disjoint_left.2 fun l a b => by
    simp only [mem_range, mem_Ioo] at a b; omega), relCoeff, mul_add, a1, mul_left_comm, a2, e2, sum_union d2,
    sum_union d2, a3, a4]
  ring

theorem relCoeff_near {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {t : ℕ} (h : t < ks.length) :
    Near (8 * sizes.getD t 0) (ks.getD t 0) (steps.getD j default).pos (relCoeff steps i j σ t) := by
  classical
  rw [Near, rest_eq hs ht hij hj hp σ h]
  set p := (steps.getD j default).pos
  let I := {l ∈ range (j + 1) | (steps.getD l default).table = t}
  have inj : Set.InjOn (fun l => (steps.getD l default).pos) I := fun a ha b hb e => by
    obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 ha)
    obtain ⟨b1, b2⟩ := mem_filter.1 (mem_coe.1 hb)
    have := mem_range.1 a1
    have := mem_range.1 b1
    simp only at e
    rcases lt_trichotomy a b with h | h | h
    · have := ht.lt h (by omega); omega
    · exact h
    · have := ht.lt h (by omega); omega
  calc _ ≤ ∑ l ∈ range (j + 1), |(if l < i then 1 else 1 - σ) * (coef steps l t * 2 ^ (steps.getD l default).pos)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range (j + 1), if (steps.getD l default).table = t then
          2 * (2 * sizes.getD t 0 * 2 ^ (steps.getD l default).pos : ℤ) else 0 := sum_le_sum fun l hl => by
        by_cases e : (steps.getD l default).table = t
        · rw [ite_eq_left e, abs_mul, abs_mul, abs_pow, abs_two]
          have c1 : |if l < i then 1 else 1 - σ| ≤ 2 := by split <;> rcases hσ with rfl | rfl <;> decide
          have c2 := coef_le hs (show l < _ by have := mem_range.1 hl; omega) t
          gcongr
        · rw [ite_eq_right e, coef, ite_eq_right e]; simp
    _ = 4 * sizes.getD t 0 * ∑ q ∈ I.image fun l => (steps.getD l default).pos, (2 : ℤ) ^ q := by
        rw [← sum_filter, sum_image inj, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * sizes.getD t 0 * ∑ q ∈ range (p + 1), (2 : ℤ) ^ q := by
        gcongr
        intro q hq
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hq
        exact mem_range.2 (Nat.lt_succ_of_le (ht.le (Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 hl).1)) hj))
    _ ≤ _ := by
        have : ∑ q ∈ range (p + 1), (2 : ℤ) ^ q ≤ 2 * 2 ^ p := by
          induction p with
          | zero => simp
          | succ p ih => rw [sum_range_succ, pow_succ]; omega
        push_cast
        nlinarith [Int.natCast_nonneg (sizes.getD t 0)]

omit hs in
theorem relCoeff_odd {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : relCoeff steps i j σ (steps.getD j default).table % 2 = 1 := by
  have h1 : 2 ∣ ∑ l ∈ Ioo j steps.length, 2 ^ ((steps.getD l default).pos - (steps.getD j default).pos) *
      coef steps l (steps.getD j default).table := dvd_sum fun l hl => by
    have hl := mem_Ioo.1 hl
    rcases ht.lt hl.1 hl.2 with h | h
    · exact (dvd_pow_self 2 (by omega)).mul_right _
    · rw [coef, ite_eq_right h.2.ne', mul_zero]; exact dvd_zero 2
  have h2 : ∑ l ∈ Icc i j, coef steps l (steps.getD j default).table = (steps.getD j default).digit := by
    rw [sum_eq_single_of_mem j (mem_Icc.2 ⟨hij, le_rfl⟩) fun l hl hne => ?_, coef, ite_eq_left rfl]
    have hl := mem_Icc.1 hl
    have := ht.lt (lt_of_le_of_ne hl.2 hne) hj
    have := ht.le hl.1 (show l < _ by omega)
    exact ite_eq_right (by omega)
  have := digit_odd (steps.getD j default)
  rw [relCoeff, h2]
  rcases hσ with rfl | rfl <;> omega

/-- At position 0 the rest is not the second point alone. -/
theorem relCoeff_tail {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (h0 : (steps.getD j default).pos = 0) (hl : 2 ≤ ks.length)
    (hk : ks.getD 0 0 % 2 = 1 ∨ ks.getD 1 0 % 2 = 0) :
    ¬ (ks.getD 0 0 - relCoeff steps i j σ 0 = 0 ∧ ks.getD 1 0 - relCoeff steps i j σ 1 = 1) := by
  rintro ⟨e0, e1⟩
  have r0 := rest_eq hs ht hij hj hp σ (t := 0) (by omega)
  have r1 := rest_eq hs ht hij hj hp σ (t := 1) (by omega)
  rw [h0, pow_zero, one_mul] at r0 r1
  rw [e0] at r0
  rw [e1] at r1
  -- some entry below `i` is for table 1, at position 0
  obtain ⟨m, hm, hm1⟩ : ∃ m < i, (steps.getD m default).table = 1 := by
    by_contra! hc
    have : (2 : ℤ) ∣ 1 := r1 ▸ dvd_sum fun l _ => by
      split
      · rw [coef, ite_eq_right (hc l ‹_›)]; simp
      · exact Dvd.dvd.mul_right (by rcases hσ with rfl | rfl <;> decide) _
    omega
  have low (l) (hl : l ≤ j) : (steps.getD l default).pos = 0 := by have := ht.le hl hj; omega
  have even (t) (h : ∀ l < steps.length, (steps.getD l default).pos = 0 → (steps.getD l default).table ≠ t)
      (s : Finset ℕ) (hs : ∀ l ∈ s, l < steps.length) :
      (2 : ℤ) ∣ ∑ l ∈ s, coef steps l t * 2 ^ (steps.getD l default).pos := dvd_sum fun l hl => by
    by_cases e : (steps.getD l default).pos = 0
    · rw [coef, ite_eq_right (h l (hs l hl) e)]; simp
    · exact (dvd_pow_self 2 e).mul_left _
  rcases hk with hk | hk
  · have first : (steps.getD 0 default).table = 0 := by
      by_contra hc
      have := even 0 (fun l hl e e' => by
        rcases l with _ | l
        · exact hc e'
        · have := ht.lt (show 0 < l + 1 by omega) hl; omega) _ fun l => mem_range.1
      rw [← value_eq hs (by omega)] at this
      omega
    rw [sum_eq_single_of_mem 0 (by simp) fun l hl hne => ?_, ite_eq_left (by omega), coef, ite_eq_left first,
      low 0 (by omega)] at r0
    · have := digit_odd (steps.getD 0 default); omega
    · have hl := mem_range.1 hl
      have := ht.lt (show 0 < l by omega) (show l < _ by omega)
      have := low l (by omega)
      have ne : (steps.getD l default).table ≠ 0 := by omega
      rw [coef, ite_eq_right ne, zero_mul, mul_zero]
  · have e := value_eq hs (t := 1) (by omega)
    rw [← add_sum_erase _ _ (mem_range.2 (show m < _ by omega)), coef, ite_eq_left hm1, low m (by omega)] at e
    have : (2 : ℤ) ∣ ∑ l ∈ (range steps.length).erase m, coef steps l 1 * 2 ^ (steps.getD l default).pos :=
      dvd_sum fun l hl => by
        obtain ⟨hne, hl⟩ := mem_erase.1 hl
        have hl := mem_range.1 hl
        by_cases e : (steps.getD l default).pos = 0
        · have := low m (by omega)
          rw [coef, ite_eq_right fun e' => ?_]; · simp
          rcases lt_or_gt_of_ne hne with h | h
          · have := ht.lt h (by omega); omega
          · have := ht.lt h hl; omega
        · exact (dvd_pow_self 2 e).mul_left _
    have := digit_odd (steps.getD m default)
    omega

end

theorem Exceptional.rel {A : Type*} [AddCommGroup A] {sizes : List ℕ} {ks : List ℤ} {steps : List PosStep}
    (hs : checkSteps sizes ks steps) {P : ℕ → A} (h : Exceptional P steps) :
    ∃ j < steps.length, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∑ t ∈ range ks.length, relCoeff steps j j σ t • P t = 0 := by
  obtain ⟨j, hj, h | h⟩ := h
  · exact ⟨j, by omega, -1, .inr rfl, by rw [relCoeff_sum hs P (by omega), h]; simp⟩
  · exact ⟨j, by omega, 1, .inl rfl, by rw [relCoeff_sum hs P (by omega), h]; simp⟩

/-! ## Summers -/
variable {C : Curve} {h : ℕ}

/-- The routine decides every accepted list that is not empty, has the property `side` and meets no exceptional addition;
`paired` says that it may add neighbours of one position first. -/
def Summer.Decides (sm : Summer C h) (paired : Bool) (side : List PosStep → Prop) : Prop :=
  ∀ ks steps P₀ P₁, P₀ ≠ 0 → P₁ ≠ 0 → steps ≠ [] → sm.Accepts ks steps → side steps →
    ¬ Exceptional (tables h P₀ P₁) steps → (paired → ¬ ExceptionalPair (tables h P₀ P₁) steps) →
    (sm.core steps P₀ P₁).2.2 ≠ 0

private theorem Near.abs_le_zero {p : ℕ} {x : ℤ} (hx : Near 0 0 p x) : 2 ^ p * x = 0 := by
  rw [Near, Nat.cast_zero, zero_mul, zero_sub, abs_neg] at hx
  exact abs_nonpos_iff.1 hx

theorem shorter_lt (k : C.S) : (shorter k).natAbs < 2 ^ (C.bits - 1) := by
  have h1 := ZMod.val_lt k
  have h2 : C.n < 2 ^ (C.bits - 1 + 1) := by
    rw [Nat.sub_add_cancel (by have := C.bits_large; omega)]; exact C.n_lt_p.trans C.p_upper
  unfold shorter
  split <;> rename_i hb
  · have := Nat.ge_two_pow_of_testBit hb
    rw [pow_succ] at h2; omega
  · by_contra hc
    exact hb (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (h1.trans h2))

variable {sm : Summer C h} {side : List PosStep → Prop}

/-- Two scalars for each step, computed from the steps alone (a program; which scalars they are need not be trusted). -/
def candidates (C : Curve) (steps : List PosStep) : List C.S :=
  (List.range steps.length).flatMap fun j => [1, -1].map fun σ =>
    -((relCoeff steps j j σ 0 : C.S)⁻¹ * relCoeff steps j j σ 2)

theorem Summer.Decides.key_of_undecided (hd : sm.Decides false side) {n₀ n₂ : ℕ} (hz : sm.sizes = [n₀, 0, n₂, 0])
    (hr : ∀ a b : C.S, let ks := [shorter b, 0, shorter a, 0]
      sm.Accepts ks (sm.recode ks) ∧ Tidy (sm.recode ks) ∧ side (sm.recode ks))
    (hn : 2 ^ (C.bits - 1) + 8 * max n₀ n₂ < C.n) (a : C.S) {b : C.S} (hb : b ≠ 0) :
    let keys := candidates C (sm.recode [shorter b, 0, shorter a, 0])
    keys.length ≤ 2 * sm.most ∧ ∀ P, P ≠ 0 → (sm.sum2 a b P).2.2 = 0 → ∃ d ∈ keys, P = d • C.G := by
  obtain ⟨ha, ht, hs⟩ := hr a b
  generalize hst : sm.recode _ = steps at ha ht hs
  refine ⟨by simpa [candidates, List.length_flatMap, mul_comm] using ha.1, fun P hP hZ => ?_⟩
  have hc := ha.2.2
  have hne : steps ≠ [] := ne_nil_of_checkSteps hc (t := 0) (by simp) fun e =>
    hb (by rw [← shorter_cast b, show shorter b = 0 from e]; simp)
  simp only [Summer.sum2, Summer.sum4, Summer.plan, hst, ha, ite_true] at hZ
  obtain ⟨j, hj, σ, hσ, e⟩ := Exceptional.rel hc (by_contra fun hx => hd _ _ P P hP hP hne ha hs hx nofun hZ)
  have near (t) (h : t < 4) := relCoeff_near hc ht le_rfl hj rfl hσ (t := t) h
  have zero {p : ℕ} {x : ℤ} (hx : Near 0 0 p x) : x = 0 := by
    simpa using hx.abs_le_zero
  have n1 : relCoeff steps j j σ 1 = 0 := zero (by simpa [hz] using near 1 (by omega))
  have n3 : relCoeff steps j j σ 3 = 0 := zero (by simpa [hz] using near 3 (by omega))
  have e : (relCoeff steps j j σ 0 : C.S) • P + (relCoeff steps j j σ 2 : C.S) • C.G = 0 := by
    simpa [sum_range_succ, n1, n3, tables, intCast_smul] using e
  refine ⟨_, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨σ, by simpa using hσ, rfl⟩⟩, ?_⟩
  suffices h1 : (relCoeff steps j j σ 0 : C.S) ≠ 0 by
    linear_combination (norm := module) (relCoeff steps j j σ 0 : C.S)⁻¹ • e - inv_mul_cancel₀ h1 • P
  intro h0
  have h2 := ((smul_eq_zero_iff _ C.G).1 (show (relCoeff steps j j σ 2 : C.S) • C.G = 0 by
    rw [← e, h0]; module)).resolve_right C.G_ne_zero
  · have size {k : C.S} {x : ℤ} {m : ℕ} (hm : m ≤ max n₀ n₂) {p : ℕ}
        (hx : Near (8 * m) (shorter k) p x) : |x| < C.n := by
      have := hx.abs_le (c := C.bits - 1) (p₀ := 0) (by
        rw [Int.abs_eq_natAbs]; exact_mod_cast (shorter_lt k).le) p.zero_le
      refine this.trans_lt ?_
      exact_mod_cast lt_of_le_of_lt (by simp only [Nat.sub_zero]; omega) hn
    have z0 : relCoeff steps j j σ 0 = 0 := eq_zero_of_cast h0
      (size (le_max_left _ _) (by simpa [hz] using near 0 (by omega)))
    have z2 : relCoeff steps j j σ 2 = 0 := eq_zero_of_cast h2
      (size (le_max_right _ _) (by simpa [hz] using near 2 (by omega)))
    have odd := relCoeff_odd ht le_rfl hj rfl hσ
    have lt := ((runSteps_of_check hc hne (tables h P P)).1 _ (getD_mem hj)).1
    generalize (steps.getD j default).table = t at odd lt
    simp only [List.length_cons, List.length_nil] at lt
    interval_cases t
    exacts [by omega, by rw [n1] at odd; omega, by omega, by rw [n3] at odd; omega]

theorem Summer.Decides.seldom2 (hd : sm.Decides false side) {n₀ n₂ : ℕ} (hz : sm.sizes = [n₀, 0, n₂, 0])
    (hr : ∀ a b : C.S, let ks := [shorter b, 0, shorter a, 0]
      sm.Accepts ks (sm.recode ks) ∧ Tidy (sm.recode ks) ∧ side (sm.recode ks))
    (hn : 2 ^ (C.bits - 1) + 8 * max n₀ n₂ < C.n) : Seldom2 sm.sum2 1 (2 * sm.most) := by
  classical
  refine ⟨{0}, by simp, fun a _ b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hd.key_of_undecided hz hr hn a (by simpa using hb)
  refine ⟨((candidates C _).map (· • C.G)).toFinset, (List.toFinset_card_le _).trans (by simpa using h1),
    fun P hP h0 hZ => hP ?_⟩
  obtain ⟨d, hd, rfl⟩ := h2 P h0 hZ
  exact List.mem_toFinset.2 (List.mem_map_of_mem hd)

/-- The two numbers have at most `s` bits together. -/
def Room (s : ℕ) (k₀ k₁ : ℤ) : Prop := k₀.natAbs.size + k₁.natAbs.size ≤ s

def roomDom (l s : ℕ) (k₀ k₁ : ℤ) (τ : ℤ × ℤ × ℤ) : Prop := plainDom l k₀ k₁ τ ∧ Room s k₀ k₁

theorem Summer.Decides.nearRel {paired : Bool} (hd : sm.Decides paired side) {n₀ n₁ n₂ n₃ l top s : ℕ}
    (hz : sm.sizes = [n₀, n₁, n₂, n₃]) (hh : h ≤ C.bits)
    (hr : ∀ (k₀ k₁ : ℤ) (t : C.S), |k₀| ≤ 2 ^ l → |k₁| ≤ 2 ^ l → Room s k₀ k₁ →
      let ks := [k₀, k₁, (t.val % 2 ^ h : ℕ), (t.val / 2 ^ h : ℕ)]
      sm.Accepts ks (sm.recode ks) ∧ Tidy (sm.recode ks) ∧ side (sm.recode ks))
    (t1 : sm.top ≤ top) (t2 : l ≤ top) (t3 : C.bits ≤ top) :
    NearRel' h sm.sum4 1 h h (C.bits - h) (8 * max n₀ n₁ + 1) (8 * max n₂ n₃ + 1) top {0} (roomDom l s) := by
  rintro k₀ k₁ τ ⟨⟨b₀, b₁, hk, rfl⟩, room⟩ t ht0
  have e : ((t.val % 2 ^ h : ℕ) : ℤ) + (t.val / 2 ^ h : ℕ) * 2 ^ h = t.val := by
    exact_mod_cast Nat.mod_add_div' t.val (2 ^ h)
  have b₂ : |((t.val % 2 ^ h : ℕ) : ℤ)| ≤ 2 ^ h := by
    rw [Nat.abs_cast]; exact_mod_cast (Nat.mod_lt _ (by positivity)).le
  have b₃ : |((t.val / 2 ^ h : ℕ) : ℤ)| ≤ 2 ^ (C.bits - h) := by
    rw [Nat.abs_cast]
    have : t.val / 2 ^ h ≤ 2 ^ (C.bits - h) := Nat.div_le_of_le_mul (by
      rw [← pow_add, Nat.add_sub_cancel' hh]; exact ((ZMod.val_lt t).trans (C.n_lt_p.trans C.p_upper)).le)
    exact_mod_cast this
  refine ⟨_, _, by rw [e]; simp, b₂, b₃, fun P Q hP hQ hZ => ?_⟩
  obtain ⟨ha, ht, hs⟩ := hr k₀ k₁ t b₀ b₁ room
  have hne : sm.recode _ ≠ [] := fun h0 => by
    have z (i) (hi : i < 4) := by_contra fun hk => ne_nil_of_checkSteps ha.2.2 (t := i) hi hk h0
    have z2 := z 2 (by omega)
    have z3 := z 3 (by omega)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at z2 z3
    rw [z2, z3] at e
    exact ht0 (by rw [mem_singleton, ← ZMod.val_eq_zero]; omega)
  simp only [Summer.sum4, Summer.plan, ha, ite_true] at hZ
  generalize ((t.val % 2 ^ h : ℕ) : ℤ) = k₂ at *
  generalize ((t.val / 2 ^ h : ℕ) : ℤ) = k₃ at *
  generalize sm.recode _ = steps at *
  have hc := ha.2.2
  have four (a : ℕ → ℤ) : ∑ t ∈ range [k₀, k₁, k₂, k₃].length, a t • tables h P Q t =
      a 0 • P + a 1 • Q + (((a 2 + a 3 * 2 ^ h : ℤ) : C.S) * 1) • C.G := by
    rw [mul_one, intCast_smul, add_zsmul, mul_zsmul, ← add_assoc]
    simp [sum_range_succ, tables]
  have tab {j} (hj : j < steps.length) : (steps.getD j default).table < 4 :=
    ((runSteps_of_check hc hne (tables h P Q)).1 _ (getD_mem hj)).1
  have ne {a : ℕ → ℤ} {t} (ht : t < 4) (odd : a t % 2 = 1) : ¬ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0) := by
    interval_cases t <;> omega
  have sz : sm.sizes.getD 0 0 = n₀ ∧ sm.sizes.getD 1 0 = n₁ ∧ sm.sizes.getD 2 0 = n₂ ∧ sm.sizes.getD 3 0 = n₃ := by
    simp [hz]
  have main {i j σ} (hij : i ≤ j) (hj : j < steps.length) (hp : (steps.getD i default).pos = (steps.getD j default).pos)
      (hσ : σ = 1 ∨ σ = -1) (e : accBefore (tables h P Q) steps j +
        σ • ∑ l ∈ Icc i j, (steps.getD l default).operand (tables h P Q) = 0) := by
    have near (t) (h : t < 4) := relCoeff_near hc ht hij hj hp hσ (t := t) h
    exact (⟨_, (ha.2.1 _ (getD_mem hj)).trans t1, _, _, _, _, ne (tab hj) (relCoeff_odd ht hij hj hp hσ),
      (near 0 (by omega)).mono (by omega), (near 1 (by omega)).mono (by omega),
      (near 2 (by omega)).mono (by omega), (near 3 (by omega)).mono (by omega),
      by rw [← four, relCoeff_sum hc _ hj, e],
      fun h0 h => relCoeff_tail hc ht hij hj hp hσ h0 (by simp) hk ⟨h.1, h.2.1⟩⟩ :
      ∃ p ≤ top, ∃ a₀ a₁ a₂ a₃ : ℤ, ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧
        Near (8 * max n₀ n₁ + 1) k₀ p a₀ ∧ Near (8 * max n₀ n₁ + 1) k₁ p a₁ ∧ Near (8 * max n₂ n₃ + 1) k₂ p a₂ ∧
        Near (8 * max n₂ n₃ + 1) k₃ p a₃ ∧ a₀ • P + a₁ • Q + (((a₂ + a₃ * 2 ^ h : ℤ) : C.S) * 1) • C.G = 0 ∧
        (p = 0 → ¬ (k₀ - a₀ = 0 ∧ k₁ - a₁ = 1 ∧ ((k₂ - a₂ + (k₃ - a₃) * 2 ^ h : ℤ) : C.S) * 1 = (0 : ℤ))))
  by_cases hx : Exceptional (tables h P Q) steps
  · obtain ⟨j, hj, e | e⟩ := hx
    · exact main (j := j) le_rfl (by omega) rfl (.inr rfl) (by rw [Icc_self, sum_singleton, e]; module)
    · exact main (j := j) le_rfl (by omega) rfl (.inl rfl) (by rw [Icc_self, sum_singleton, e]; module)
  obtain ⟨i, hi, hp, hx⟩ : ExceptionalPair (tables h P Q) steps :=
    by_contra fun hy => hd _ _ P Q hP hQ hne ha hs hx (fun _ => hy) hZ
  have pair {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (e : (steps.getD i default).operand (tables h P Q) +
      σ • (steps.getD (i + 1) default).operand (tables h P Q) = 0) := by
    have small (t) : |coef steps i t + σ * coef steps (i + 1) t| ≤ (8 * sm.sizes.getD t 0 : ℕ) := by
      have := abs_le.1 (coef_le hc (show i < _ by omega) t)
      have := abs_le.1 (coef_le hc hi t)
      rcases hσ with rfl | rfl <;> rw [abs_le] <;> omega
    have up {k : ℤ} {c : ℕ} (hk : |k| ≤ 2 ^ c) (hc : c ≤ top) : |k| ≤ 2 ^ top :=
      hk.trans (pow_le_pow_right₀ one_le_two hc)
    have tpos : top ≠ 0 := by have := C.bits_large; omega
    exact (⟨top, le_rfl, _, _, _, _, ne (a := fun t => coef steps i t + σ * coef steps (i + 1) t)
      (tab (show i < _ by omega)) (by
        have := ht.lt (show i < i + 1 by omega) hi
        have := digit_odd (steps.getD i default)
        have ne : (steps.getD (i + 1) default).table ≠ (steps.getD i default).table := by omega
        simp only [coef, ite_true, ne, ite_false]
        omega),
      (near_of_small (up b₀ t2) (small 0)).mono (by omega), (near_of_small (up b₁ t2) (small 1)).mono (by omega),
      (near_of_small (up b₂ (by omega)) (small 2)).mono (by omega),
      (near_of_small (up b₃ (by omega)) (small 3)).mono (by omega), by
        rw [← four fun t => coef steps i t + σ * coef steps (i + 1) t, ← e, operand_eq hc _ hi,
          operand_eq hc _ (show i < _ by omega), smul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by rw [add_zsmul, mul_zsmul],
      fun h0 => absurd h0 tpos⟩ :
      ∃ p ≤ top, ∃ a₀ a₁ a₂ a₃ : ℤ, ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∧
        Near (8 * max n₀ n₁ + 1) k₀ p a₀ ∧ Near (8 * max n₀ n₁ + 1) k₁ p a₁ ∧ Near (8 * max n₂ n₃ + 1) k₂ p a₂ ∧
        Near (8 * max n₂ n₃ + 1) k₃ p a₃ ∧ a₀ • P + a₁ • Q + (((a₂ + a₃ * 2 ^ h : ℤ) : C.S) * 1) • C.G = 0 ∧
        (p = 0 → ¬ (k₀ - a₀ = 0 ∧ k₁ - a₁ = 1 ∧ ((k₂ - a₂ + (k₃ - a₃) * 2 ^ h : ℤ) : C.S) * 1 = (0 : ℤ))))
  have two : Icc i (i + 1) = {i, i + 1} := by ext l; simp only [mem_Icc, mem_insert, mem_singleton]; omega
  rcases hx with e | e | e | e
  · exact pair (.inr rfl) (by rw [e]; module)
  · exact pair (.inl rfl) (by rw [e]; module)
  · exact main (show i ≤ i + 1 by omega) hi hp (.inr rfl) (by rw [two, sum_pair (by omega)]; rw [e]; module)
  · exact main (show i ≤ i + 1 by omega) hi hp (.inl rfl) (by rw [two, sum_pair (by omega)]; rw [e]; module)

/-! ## With the sliding windows -/

theorem Summer.recode_ok (sm : Summer C h) {w L : ℕ → ℕ} {k : ℕ → ℤ}
    (hz : sm.sizes = [w 0, w 1, w 2, w 3].map fun w => 2 ^ (w - 1) / 2)
    (hr : sm.recode = Vartime.recode [w 0, w 1, w 2, w 3]) (hw : ∀ t < 4, 2 ≤ w t ∨ w t = 1 ∧ k t = 0)
    (hk : ∀ t < 4, (k t).natAbs < 2 ^ L t) (hL : ∀ t < 4, L t ≤ C.bits) (ht : C.bits ≤ sm.top)
    (hm : (L 0 + w 0) / w 0 + (L 1 + w 1) / w 1 + ((L 2 + w 2) / w 2 + (L 3 + w 3) / w 3) ≤ sm.most) :
    let ks := [k 0, k 1, k 2, k 3]
    sm.Accepts ks (sm.recode ks) ∧ Tidy (sm.recode ks) ∧
      ((sm.recode ks).map (·.table / 2)).sum ≤ (L 2 + w 2) / w 2 + (L 3 + w 3) / w 3 := by
  have hw1 (t) (h : t < 4) : 1 ≤ w t := by have := hw t h; omega
  obtain ⟨b1, b2, b3⟩ := recode_bounds hw1 hk
  simp only [hr, Summer.Accepts, hz]
  refine ⟨⟨b2.trans hm, fun s hs => (b1 s hs).1.trans ((hL _ (b1 s hs).2).trans ht),
    checkSteps_recode rfl fun t h => ?_⟩, recode_tidy fun t h => ?_, b3⟩
  all_goals have h4 : t < 4 := h
  · have := (hw t h4).imp_right And.right
    interval_cases t <;> exact this
  · have := hw1 t h4
    interval_cases t <;> exact this

/-- A routine for two scalars, with windows of `w₀` bit positions for the point and `w₂` for `G`; it may refuse more than `cap` steps
into the constant tables. -/
theorem Summer.Decides.two_key {cap w₀ w₂ : ℕ} (hd : sm.Decides false fun l => (l.map (·.table / 2)).sum ≤ cap)
    (hz : sm.sizes = [2 ^ (w₀ - 1) / 2, 0, 2 ^ (w₂ - 1) / 2, 0]) (hr : sm.recode = Vartime.recode [w₀, 1, w₂, 1])
    (hw : 2 ≤ w₀ ∧ 2 ≤ w₂) (ht : C.bits ≤ sm.top)
    (hm : (C.bits - 1 + w₀) / w₀ + 1 + ((C.bits - 1 + w₂) / w₂ + 1) ≤ sm.most)
    (hc : (C.bits - 1 + w₂) / w₂ + 1 ≤ cap)
    (hn : 2 ^ (C.bits - 1) + 8 * max (2 ^ (w₀ - 1) / 2) (2 ^ (w₂ - 1) / 2) < C.n) :
    Seldom2 sm.sum2 1 (2 * sm.most) ∧ ∀ a b : C.S, b ≠ 0 →
      let keys := candidates C (sm.recode [shorter b, 0, shorter a, 0])
      keys.length ≤ 2 * sm.most ∧ ∀ P, P ≠ 0 → (sm.sum2 a b P).2.2 = 0 → ∃ d ∈ keys, P = d • C.G := by
  refine (fun h => ⟨hd.seldom2 hz h hn, fun a _ => hd.key_of_undecided hz h hn a⟩) fun a b => ?_
  have := sm.recode_ok (w := fun t => [w₀, 1, w₂, 1].getD t 0) (L := fun t => [C.bits - 1, 0, C.bits - 1, 0].getD t 0)
    (k := fun t => [shorter b, 0, shorter a, 0].getD t 0) (by simpa using hz) hr
    (fun t h => by interval_cases t <;> simp [hw]) (fun t h => by interval_cases t <;> simp [shorter_lt])
    (fun t h => by interval_cases t <;> simp) ht (by simpa using hm)
  exact ⟨this.1, this.2.1, this.2.2.trans (by simpa using hc)⟩

theorem Summer.Decides.two {cap w₀ w₂ : ℕ} (hd : sm.Decides false fun l => (l.map (·.table / 2)).sum ≤ cap)
    (hz : sm.sizes = [2 ^ (w₀ - 1) / 2, 0, 2 ^ (w₂ - 1) / 2, 0]) (hr : sm.recode = Vartime.recode [w₀, 1, w₂, 1])
    (hw : 2 ≤ w₀ ∧ 2 ≤ w₂) (ht : C.bits ≤ sm.top)
    (hm : (C.bits - 1 + w₀) / w₀ + 1 + ((C.bits - 1 + w₂) / w₂ + 1) ≤ sm.most)
    (hc : (C.bits - 1 + w₂) / w₂ + 1 ≤ cap)
    (hn : 2 ^ (C.bits - 1) + 8 * max (2 ^ (w₀ - 1) / 2) (2 ^ (w₂ - 1) / 2) < C.n) :
    Seldom2 sm.sum2 1 (2 * sm.most) := (hd.two_key hz hr hw ht hm hc hn).1

/-- A routine for four scalars, the first two of up to `l` bits each and `s` bits together. -/
theorem Summer.Decides.four {paired : Bool} {cap w₀ w₂ w₃ l s : ℕ}
    (hd : sm.Decides paired fun l => (l.map (·.table / 2)).sum ≤ cap)
    (hz : sm.sizes = [2 ^ (w₀ - 1) / 2, 2 ^ (w₀ - 1) / 2, 2 ^ (w₂ - 1) / 2, 2 ^ (w₃ - 1) / 2])
    (hr : sm.recode = Vartime.recode [w₀, w₀, w₂, w₃]) (hw : 2 ≤ w₀ ∧ 2 ≤ w₂ ∧ 2 ≤ w₃) (ht : sm.top = C.bits)
    (hl : l < C.bits) (hh : h ≤ C.bits)
    (hm : (s + 2 * w₀) / w₀ + ((h + w₂) / w₂ + (C.bits - h + w₃) / w₃) ≤ sm.most)
    (hc : (h + w₂) / w₂ + (C.bits - h + w₃) / w₃ ≤ cap) :
    NearRel' h sm.sum4 1 h h (C.bits - h) (8 * (2 ^ (w₀ - 1) / 2) + 1)
      (8 * max (2 ^ (w₂ - 1) / 2) (2 ^ (w₃ - 1) / 2) + 1) C.bits {0} (roomDom l s) := by
  have := hd.nearRel (l := l) (s := s) (top := C.bits) hz hh (fun k₀ k₁ t b₀ b₁ room => ?_) ht.le hl.le le_rfl
  · rwa [max_self] at this
  have up {k : ℤ} (hk : |k| ≤ 2 ^ l) : k.natAbs.size ≤ C.bits := by
    have : k.natAbs ≤ 2 ^ l := by rw [Int.abs_eq_natAbs] at hk; exact_mod_cast hk
    exact Nat.size_le.2 (this.trans_lt (Nat.pow_lt_pow_right one_lt_two hl))
  have := sm.recode_ok (w := fun t => [w₀, w₀, w₂, w₃].getD t 0)
    (L := fun t => [k₀.natAbs.size, k₁.natAbs.size, h, C.bits - h].getD t 0)
    (k := fun i => [k₀, k₁, (t.val % 2 ^ h : ℕ), (t.val / 2 ^ h : ℕ)].getD i 0) hz hr
    (fun t h => by interval_cases t <;> simp [hw]) (fun i hi => ?_)
    (fun t h => by interval_cases t <;> simp [up b₀, up b₁, hh]) ht.ge (le_trans (Nat.add_le_add_right
      ((Nat.div_add_div_le_add_div ..).trans (Nat.div_le_div_right (by
        simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Room at room; omega))) _) hm)
  · exact ⟨this.1, this.2.1, this.2.2.trans hc⟩
  interval_cases i
  · exact Nat.lt_size_self _
  · exact Nat.lt_size_self _
  · exact Nat.mod_lt _ (by positivity)
  · change t.val / 2 ^ h < 2 ^ (C.bits - h)
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hh]
    exact (ZMod.val_lt t).trans (C.n_lt_p.trans C.p_upper)

/-- The order of ties matters. For `P₀ = -2`, `P₁ = 7` and `G = 1` the sum `P₀ + P₁ + 2 G` is the target `P₁`. If `P₁` is added last,
the accumulator passes through zero; if `P₀` is, it does not. -/
example : let P : ℕ → ℤ := fun t => [-2, 7, 1].getD t 0
    Exceptional P [⟨0, 1, 0, false⟩, ⟨0, 0, 0, false⟩, ⟨1, 2, 0, false⟩] ∧
      ¬ Exceptional P [⟨0, 0, 0, false⟩, ⟨0, 1, 0, false⟩, ⟨1, 2, 0, false⟩] := by
  refine ⟨⟨1, by decide, .inr (by decide)⟩, ?_⟩
  rintro ⟨i, hi, h⟩
  have : i < 2 := by simp only [List.length_cons, List.length_nil] at hi; omega
  interval_cases i <;> revert h <;> decide

end NistP.Vartime
