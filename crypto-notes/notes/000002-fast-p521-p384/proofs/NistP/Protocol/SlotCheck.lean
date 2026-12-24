import NistP.Protocol.SlotCheckExec
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The check on words implies the check on integers

This is soundness; a list that does not pass costs time only. What the planners return is the subject of
`NistP.Vartime.Recode`.
-/
namespace NistP.Vartime
open Finset

private theorem mask_eq_zero {b : Bool} : mask b = 0 ↔ b = false := by
  cases b <;> decide

private theorem or_zero_iff {x y : Word} : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff

private theorem and_mask (x : Word) (n : ℕ) (m : Word) (h : m.toNat = 2 ^ n - 1) :
    (x &&& m).toNat = x.toNat % 2 ^ n := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

private theorem pos_toNat (w : Word) : (w &&& 0xffff).toNat = (PosStep.ofWord w.toNat).pos :=
  and_mask w 16 _ (by decide)

private theorem table_toNat (w : Word) : (w >>> 32 &&& 3).toNat = (PosStep.ofWord w.toNat).table := by
  rw [and_mask _ 2 _ (by decide), BitVec.toNat_ushiftRight]; rfl

private theorem digit_toNat (w : Word) :
    (w >>> 15 &&& 510 ||| 1).toNat = 2 * (PosStep.ofWord w.toNat).index + 1 := by
  have h : ∀ y < 2 ^ 9, y &&& 510 ||| 1 = 2 * (y / 2) + 1 := by decide +kernel
  have e : w.toNat >>> 15 &&& 510 = (w.toNat >>> 15 % 2 ^ 9) &&& 510 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]; rfl
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change w.toNat >>> 15 &&& 510 ||| 1 = _
  rw [e, h _ (Nat.mod_lt _ (by decide))]
  simp only [PosStep.ofWord, Nat.shiftRight_eq_div_pow]
  omega

/-- The sign of the scalar of table `t`. -/
def signOf (signs : Word) (t : ℕ) : ℤ := if signs.getLsbD t then -1 else 1

/-- What a step adds to its slot. -/
private def contrib (signs : Word) (s : PosStep) : ℤ :=
  signOf signs s.table * s.digit * 2 ^ (s.pos % 32)

private theorem contrib_word (signs w : Word) :
    ((w >>> 15 &&& 510 ||| 1) <<< (w &&& 0xffff &&& 31).toNat ^^^
        mask ((w >>> 24 ^^^ signs >>> (w >>> 32 &&& 3).toNat).getLsbD 0)) -
      mask ((w >>> 24 ^^^ signs >>> (w >>> 32 &&& 3).toNat).getLsbD 0) =
    BitVec.ofInt 64 (contrib signs (PosStep.ofWord w.toNat)) := by
  have hd : (w >>> 15 &&& 510 ||| 1) <<< (w &&& 0xffff &&& 31).toNat = BitVec.ofInt 64
      ((2 * (PosStep.ofWord w.toNat).index + 1 : ℕ) * 2 ^ ((PosStep.ofWord w.toNat).pos % 32)) := by
    rw [and_mask _ 5 _ (by decide), pos_toNat, ← digit_toNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    norm_cast
  have hn : (PosStep.ofWord w.toNat).neg = w.getLsbD 24 := rfl
  rw [hd, table_toNat, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
    contrib, signOf, PosStep.digit, hn, Nat.add_zero, Nat.add_zero]
  generalize ((2 * (PosStep.ofWord w.toNat).index + 1 : ℕ) : ℤ) = d
  generalize (2 : ℤ) ^ _ = e
  have hneg (x : Word) : (x ^^^ mask true) - mask true = -x := by
    rw [mask, ite_eq_left rfl, BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_iff_eq_add,
      BitVec.add_assoc]
    simp
  cases w.getLsbD 24 <;> cases signs.getLsbD _ <;>
    simp [hneg, show mask false = 0 from rfl, BitVec.ofInt_neg]

variable {c : SlotParams} {widths signs : Word}

private def slotOf (c : SlotParams) (s : PosStep) : ℕ :=
  s.table * c.slots + (s.pos >>> 5 &&& (c.slots - 1))

private def slotSum (c : SlotParams) (signs : Word) (l : List PosStep) (j : ℕ) : ℤ :=
  (l.map fun s => if j = slotOf c s then contrib signs s else 0).sum

private theorem total_eq (l : List Word) (s : SlotState) (j : ℕ) :
    (l.foldl (slotStep c widths signs) s).total j =
      s.total j + BitVec.ofInt 64 (slotSum c signs (l.map fun w => .ofWord w.toNat) j) := by
  induction l generalizing s with
  | nil => simp [slotSum]
  | cons w l ih =>
    rw [List.foldl_cons, ih, List.map_cons, slotSum, slotSum, List.map_cons, List.sum_cons,
      BitVec.ofInt_add, ← BitVec.add_assoc]
    congr 1
    simp only [slotStep, contrib_word]
    rw [pos_toNat, table_toNat, slotOf]
    split <;> simp

private theorem abs_slotSum (l : List Word) (j : ℕ) :
    |slotSum c signs (l.map fun w => .ofWord w.toNat) j| ≤ l.length * 2 ^ 40 := by
  induction l with
  | nil => simp [slotSum]
  | cons w l ih =>
    rw [List.map_cons, slotSum, List.map_cons, List.sum_cons, ← slotSum, List.length_cons]
    have h : |contrib signs (.ofWord w.toNat)| ≤ 2 ^ 40 := by
      have h1 : |signOf signs (PosStep.ofWord w.toNat).table| = 1 := by
        unfold signOf; split <;> rfl
      have h2 : |(PosStep.ofWord w.toNat).digit| ≤ 2 ^ 9 := by
        have : (PosStep.ofWord w.toNat).index < 2 ^ 8 := Nat.mod_lt _ (by decide)
        unfold PosStep.digit; rw [abs_le]; split <;> omega
      have h3 : (2 : ℤ) ^ ((PosStep.ofWord w.toNat).pos % 32) ≤ 2 ^ 31 :=
        pow_le_pow_right₀ (by decide) (by omega)
      rw [contrib, abs_mul, abs_mul, h1, one_mul, abs_of_nonneg (a := 2 ^ _) (by positivity)]
      exact (mul_le_mul h2 h3 (by positivity) (by positivity)).trans (by norm_num)
    rw [abs_le] at *
    push_cast
    split <;> omega

private theorem bad_spec (hw : ∀ t < 4, 1 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 64)
    (l : List Word) (s : SlotState) (h : (l.foldl (slotStep c widths signs) s).bad = 0) :
    s.bad = 0 ∧ s.last.toNat ≤ (l.foldl (slotStep c widths signs) s).last.toNat ∧
    rising (l.map fun w => .ofWord w.toNat) ∧
    ∀ st ∈ l.map fun w => PosStep.ofWord w.toNat, s.last.toNat ≤ st.pos ∧
      st.pos ≤ (l.foldl (slotStep c widths signs) s).last.toNat ∧
      st.index < 2 ^ ((widthOf widths st.table).toNat - 1) / 2 := by
  induction l generalizing s with
  | nil => simpa [rising] using h
  | cons w l ih =>
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih _ h
    have hl : (slotStep c widths signs s w).last.toNat = (PosStep.ofWord w.toNat).pos := pos_toNat w
    rw [hl] at h2 h4
    simp only [slotStep, or_zero_iff, mask_eq_zero] at h1
    obtain ⟨⟨⟨a, -⟩, b⟩, d⟩ := h1
    have b' : s.last.toNat ≤ (PosStep.ofWord w.toNat).pos := by
      rw [← pos_toNat]; simpa [BitVec.ult] using b
    have d' : (PosStep.ofWord w.toNat).index <
        2 ^ ((widthOf widths (PosStep.ofWord w.toNat).table).toNat - 1) / 2 := by
      have := congrArg BitVec.toNat d
      rw [BitVec.toNat_ushiftRight, digit_toNat, table_toNat] at this
      obtain ⟨w1, w2⟩ := hw (PosStep.ofWord w.toNat).table (Nat.mod_lt _ (by decide))
      generalize widthOf widths _ = x at this w1 w2 ⊢
      have e : (x - 1).toNat % 64 = x.toNat - 1 := by
        rw [BitVec.toNat_sub]; change (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 % 64 = _; omega
      rw [e, Nat.shiftRight_eq_div_pow] at this
      have h5 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 this
      rcases Nat.eq_zero_or_pos (x.toNat - 1) with h6 | h6
      · rw [h6] at h5; omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h6.ne'
        rw [hm, pow_succ] at h5 ⊢; omega
    refine ⟨a, by omega, ?_, ?_⟩
    · cases l with
      | nil => rfl
      | cons v l =>
        have := (h4 (.ofWord v.toNat) (by simp)).1
        simp only [List.map_cons, rising, Bool.and_eq_true, decide_eq_true_eq] at h3 ⊢
        exact ⟨this, h3⟩
    · rw [List.map_cons, List.forall_mem_cons]
      exact ⟨⟨b', h2, d'⟩, fun st hs => ⟨by have := h4 st hs; omega, (h4 st hs).2⟩⟩

private theorem carryChain_spec {total part : ℕ → Word} {T : ℕ → ℤ}
    (hT : ∀ j, total j = BitVec.ofInt 64 (T j) ∧ |T j| ≤ 2 ^ 61) (hp : ∀ j, (part j).toNat < 2 ^ 32)
    (len j : ℕ) {cy : ℤ} (hc : |cy| ≤ 2 ^ 32)
    (h : carryChain total part len j (BitVec.ofInt 64 cy) = 0) :
    cy + ∑ i ∈ range len, (T (j + i) - (part (j + i)).toNat) * 2 ^ (32 * i) = 0 := by
  induction len generalizing j cy with
  | zero =>
    have := congrArg BitVec.toInt h
    rw [carryChain, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by rw [abs_le] at hc; omega)
      (by rw [abs_le] at hc; omega)] at this
    simpa using this
  | succ len ih =>
    obtain ⟨h1, h2⟩ := hT j
    have h3 := hp j
    have hx : total j - part j + BitVec.ofInt 64 cy =
        BitVec.ofInt 64 (T j - (part j).toNat + cy) := by
      rw [BitVec.ofInt_add, sub_eq_add_neg (T j), BitVec.ofInt_add, BitVec.ofInt_neg, h1,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]
    simp only [carryChain, hx, or_zero_iff] at h
    generalize hX : T j - (part j).toNat + cy = X at h
    rw [abs_le] at h2 hc
    have hi : (BitVec.ofInt 64 X).toInt = X := by
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    have hlow : X % 2 ^ 32 = 0 := by
      have := congrArg BitVec.toNat h.1
      rw [and_mask _ 32 _ (by decide), BitVec.toNat_ofInt] at this
      change _ = 0 at this
      omega
    have hs : (BitVec.ofInt 64 X).sshiftRight 32 = BitVec.ofInt 64 (X / 2 ^ 32) := by
      rw [← BitVec.ofInt_toInt (x := BitVec.sshiftRight _ _), BitVec.toInt_sshiftRight, hi,
        Int.shiftRight_eq_div_pow]
      rfl
    have := ih (j + 1) (cy := X / 2 ^ 32) (by rw [abs_le]; omega) (hs ▸ h.2)
    rw [sum_range_succ']
    have e : ∑ i ∈ range len, (T (j + (i + 1)) - (part (j + (i + 1))).toNat) * 2 ^ (32 * (i + 1)) =
        2 ^ 32 * ∑ i ∈ range len, (T (j + 1 + i) - (part (j + 1 + i)).toNat) * 2 ^ (32 * i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show j + (i + 1) = j + 1 + i by omega]; ring
    rw [e]
    simp only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one]
    omega

private theorem wordsValue_succ (k : ℕ → Word) (len o : ℕ) :
    wordsValue k (len + 1) o = wordsValue k len o + (k (o + len)).toNat * 2 ^ (64 * len) := by
  induction len generalizing o with
  | zero => simp [wordsValue]
  | succ len ih =>
    rw [wordsValue, ih, wordsValue, show o + 1 + len = o + (len + 1) by omega]; ring

private theorem halfWord_lt (k : ℕ → Word) (t j : ℕ) : (halfWord c k t j).toNat < 2 ^ 32 := by
  unfold halfWord
  split_ifs
  · decide
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (k (t * c.stride + j / 2)).isLt
    omega
  · rw [and_mask _ 32 _ (by decide)]; omega

private theorem sum_halfWord (k : ℕ → Word) (t : ℕ) {len : ℕ} (h : 2 * c.W ≤ len) :
    ∑ i ∈ range len, (halfWord c k t i).toNat * 2 ^ (32 * i) = wordsValue k c.W (t * c.stride) := by
  have key : ∀ m ≤ c.W, ∑ i ∈ range (2 * m), (halfWord c k t i).toNat * 2 ^ (32 * i) =
      wordsValue k m (t * c.stride) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih (by omega), wordsValue_succ, halfWord,
        halfWord, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), and_mask _ 32 _ (by decide), BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
      generalize (k _).toNat = x
      conv_rhs => rw [← Nat.mod_add_div x (2 ^ 32)]
      ring
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, key _ le_rfl, sum_eq_zero, add_zero]
  intro i _
  rw [halfWord, ite_eq_left (by omega)]; simp

private theorem sum_slotSum {e : ℕ} (he : c.slots = 2 ^ e) {len : ℕ} (hl : len ≤ c.slots) (t : ℕ)
    (l : List PosStep) (h : ∀ s ∈ l, s.pos / 32 < len) :
    ∑ i ∈ range len, slotSum c signs l (t * c.slots + i) * 2 ^ (32 * i) =
      signOf signs t * tableValue l t := by
  induction l with
  | nil => simp [slotSum, tableValue]
  | cons s l ih =>
    obtain ⟨hs, h⟩ := List.forall_mem_cons.1 h
    have hslot : slotOf c s = s.table * c.slots + s.pos / 32 := by
      rw [slotOf, he, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega)]
    simp only [slotSum, tableValue, List.map_cons, List.sum_cons, add_mul, mul_add,
      sum_add_distrib] at ih ⊢
    rw [ih h, hslot]
    congr 1
    by_cases ht : s.table = t
    · rw [sum_eq_single (s.pos / 32), ht, ite_eq_left rfl, ite_eq_left rfl, contrib, ht, mul_assoc,
        mul_assoc, ← pow_add, Nat.mod_add_div]
      · intro i _ hi; rw [ht, ite_eq_right (by omega), zero_mul]
      · intro hi; exact absurd (mem_range.2 hs) hi
    · rw [ite_eq_right ht, mul_zero]
      refine sum_eq_zero fun i hi => ?_
      have hi := mem_range.1 hi
      rw [ite_eq_right, zero_mul]
      intro hj
      have h1 : (t * c.slots + i) / c.slots = t := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [hj, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)] at h1
      exact ht h1

private theorem foldl_or_eq_zero {f : ℕ → Word} (l : List ℕ) (a : Word)
    (h : l.foldl (fun a t => a ||| f t) a = 0) : a = 0 ∧ ∀ t ∈ l, f t = 0 := by
  induction l generalizing a with
  | nil => simpa using h
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    replace h1 := or_zero_iff.1 h1
    exact ⟨h1.1, List.forall_mem_cons.2 ⟨h1.2, h2⟩⟩

/-- What the constants have to satisfy. -/
def SlotParams.Ok (c : SlotParams) : Prop :=
  (∃ e, c.slots = 2 ^ e) ∧ c.used ≤ c.slots ∧ c.most ≤ 2 ^ 21 ∧ c.bits < 2 ^ 64

/-- STATUS: The constants for P-384 and P-521 meet the side conditions of the check on words. -/
theorem slots_ok : slots384.Ok ∧ slots521.Ok :=
  ⟨⟨⟨4, rfl⟩, by decide, by decide, by decide⟩, ⟨5, rfl⟩, by decide, by decide, by decide⟩

/-- The number of entries that a width allows; none for the width 1. -/
def tableSize (widths : Word) (t : ℕ) : ℕ := 2 ^ ((widthOf widths t).toNat - 1) / 2

/-- The signed scalar of table `t`, and zero for a table that is not compared. -/
def tableScalar (c : SlotParams) (rows : List ℕ) (k : ℕ → Word) (signs : Word) (t : ℕ) : ℤ :=
  if t ∈ rows then signOf signs t * wordsValue k c.W (t * c.stride) else 0

/-- STATUS: If the check on 64-bit words accepts, where all widths are in `1 … 64` and the tables that
are not compared have the width 1, then the list of steps is not empty and passes the check on
integers for the signed scalars in memory. -/
theorem checkSteps_of_slotCheck (hc : c.Ok) {rows : List ℕ} {steps : List Word} {count : Word}
    {k : ℕ → Word} (hlen : c.most ≤ steps.length)
    (hw : ∀ t < 4, 1 ≤ (widthOf widths t).toNat ∧ (widthOf widths t).toNat ≤ 64)
    (hr : ∀ t < 4, t ∉ rows → widthOf widths t = 1)
    (h : slotCheck c rows steps count k widths signs) :
    let l := (steps.take count.toNat).map fun w => PosStep.ofWord w.toNat
    let size := tableSize widths
    let ks := tableScalar c rows k signs
    1 ≤ count.toNat ∧ count.toNat ≤ c.most ∧ l.length = count.toNat ∧ l ≠ [] ∧
      (∀ s ∈ l, s.pos ≤ c.bits) ∧
      checkSteps [size 0, size 1, size 2, size 3] [ks 0, ks 1, ks 2, ks 3] l := by
  obtain ⟨⟨e, he⟩, hu, hm, hb⟩ := hc
  simp only [slotCheck, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := foldl_or_eq_zero _ _ h
  rw [or_zero_iff, mask_eq_zero] at h1
  obtain ⟨h3, -, h4, h5⟩ := bad_spec hw _ _ h1.1
  simp only [or_zero_iff, mask_eq_zero] at h3
  have c1 : 1 ≤ count.toNat := by
    have : count ≠ 0 := by simpa using h3.1
    exact Nat.pos_of_ne_zero fun h => this (BitVec.eq_of_toNat_eq h)
  have c2 : count.toNat ≤ c.most := by
    have := h3.2
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at this
    omega
  have c3 := h1.2
  rw [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.mod_eq_of_lt hb] at c3
  rw [Nat.min_eq_left c2] at h2 h4 h5 c3
  intro l size ks
  have hll : l.length = count.toNat := by simp [l]; omega
  have hpos : ∀ s ∈ l, s.pos ≤ c.bits := fun s hs => by have := h5 s hs; omega
  have htab : ∀ s ∈ l, s.table < 4 := fun s hs => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hs
    exact Nat.mod_lt _ (by decide)
  have hval : ∀ t < 4, tableValue l t = ks t := by
    intro t ht
    by_cases hrow : t ∈ rows
    · have := carryChain_spec (T := fun j => slotSum c signs l (t * c.slots + j)) (cy := 0)
        (fun j => ⟨by rw [total_eq]; simp [l], (abs_slotSum _ _).trans (by
          have : (steps.take count.toNat).length ≤ 2 ^ 21 := by simp; omega
          omega)⟩) (halfWord_lt k t) c.used 0 (by decide) (h2 t hrow)
      simp only [zero_add, sub_mul, sum_sub_distrib] at this
      rw [sum_slotSum he hu t l fun s hs => by
        have := hpos s hs; unfold SlotParams.used; omega] at this
      have h6 := congrArg (Nat.cast : ℕ → ℤ) 
        (sum_halfWord (c := c) k t (len := c.used) (le_max_right _ _))
      push_cast at h6
      rw [h6, sub_eq_zero] at this
      have h7 : signOf signs t * signOf signs t = 1 := by unfold signOf; split <;> rfl
      simp only [ks, tableScalar, hrow, ite_true]
      linear_combination signOf signs t * this - tableValue l t * h7
    · simp only [ks, tableScalar, hrow, ite_false, tableValue]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      rw [ite_eq_right]
      intro hst
      have := (h5 s hs).2.2
      rw [hst, hr t ht hrow] at this
      simp at this
  refine ⟨c1, c2, hll, List.ne_nil_of_length_pos (by omega), hpos, ?_⟩
  simp only [checkSteps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  refine ⟨⟨⟨rfl, h4⟩, fun s hs => ?_⟩, fun t ht => ?_⟩
  · have h8 := htab s hs
    have h9 := (h5 s hs).2.2
    generalize s.table = t at h8 h9
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    all_goals exact h9
  · have h8 : t < 4 := ht
    rw [hval t h8]
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    all_goals rfl

end NistP.Vartime
