import NistP.Vartime.Recode.Model
import NistP.Vartime.Recode.Booth
import Mathlib.Tactic.IntervalCases
/-! # One row of the loop of windows -/
namespace NistP.Vartime.Recode
open Isa NistP.Shell

variable {c : SlotParams} {k : ℕ → W} {widths signs : W} {t i : ℕ} {p n : W} {done : List PosStep}

/-- The two sets of constants. -/
def Ours (c : SlotParams) : Prop := c = slots384 ∨ c = slots521

theorem Ours.sizes (hc : Ours c) : c.bits ≤ 64 * c.W ∧ c.W ≤ 9 ∧ c.bits ≤ 521 ∧ 384 ≤ c.bits := by
  rcases hc with rfl | rfl <;> decide

/-! ## Bits -/

theorem words_bit (k : ℕ → W) (len o j : ℕ) :
    (wordsValue k len o).testBit j = (decide (j / 64 < len) && (k (o + j / 64)).getLsbD (j % 64)) := by
  induction len generalizing o j with
  | zero => simp [wordsValue]
  | succ len ih =>
    rw [wordsValue, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (k o).isLt]
    split
    · rename_i h
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp [BitVec.getLsbD]
    · rw [ih, show j / 64 = (j - 64) / 64 + 1 by omega, show j % 64 = (j - 64) % 64 by omega,
        show o + 1 + (j - 64) / 64 = o + ((j - 64) / 64 + 1) by omega]
      simp

theorem words_short (hc : Ours c) (h : RowSuits c k widths t) :
    wordsValue k c.W (t * c.stride) = wordsValue k (c.W + 2) (t * c.stride) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j / 64 < c.W
  · simp [words_bit, hj, show j / 64 < c.W + 2 by omega]
  · have := hc.sizes
    rw [Nat.testBit_lt_two_pow (h.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), words_bit]
    simp [hj]

theorem twice_bit (x j : ℕ) : (2 * x).testBit j = (decide (0 < j) && x.testBit (j - 1)) := by
  cases j with
  | zero => simp
  | succ j => simp [Nat.testBit_succ]

theorem doubled_bit {j b : ℕ} (hj : j < c.W + 2) (hb : b < 64) :
    (doubled c k t j).getLsbD b = (2 * wordsValue k (c.W + 2) (t * c.stride)).testBit (64 * j + b) := by
  rw [twice_bit, words_bit, doubled]
  rcases Nat.eq_zero_or_pos b with rfl | b0
  · rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp only [ite_true, BitVec.getLsbD_shiftLeft]; simp
    · rw [ite_eq_right (by omega), ite_eq_left hj, show (64 * j + 0 - 1) / 64 = j - 1 by omega, show (64 * j + 0 - 1) % 64 = 63 by omega,
        show t * c.stride + (j - 1) = t * c.stride + j - 1 by omega]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.add_zero]
      simp [j0, show j - 1 < c.W + 2 by omega]
  · rw [show (64 * j + b - 1) / 64 = j by omega, show (64 * j + b - 1) % 64 = b - 1 by omega]
    split
    · subst j
      simp only [BitVec.getLsbD_shiftLeft, Nat.add_zero]
      simp [hb, show ¬ b < 1 by omega, b0]
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_of_ge (k (t * c.stride + j - 1)) (63 + b) (by omega)]
      simp [hj, hb, show ¬ b < 1 by omega, show 0 < 64 * j + b by omega]

theorem fetch_bit (lo hi p : W) {b : ℕ} (hb : b < 64) : (fetch lo hi p).getLsbD b =
    if p.toNat % 64 + b < 64 then lo.getLsbD (p.toNat % 64 + b) else hi.getLsbD (p.toNat % 64 + b - 64) := by
  have e : (~~~p).toNat % 64 = 63 - p.toNat % 64 := by have := p.isLt; rw [BitVec.toNat_not]; omega
  have r64 : p.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [fetch, e]
  generalize p.toNat % 64 = r at *
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split
  · by_cases a : b < 63 - r
    · simp [a]
    · simp [show b - (63 - r) < 1 by omega]
  · rw [BitVec.getLsbD_of_ge lo _ (by omega), show r + b - 64 = b - (63 - r) - 1 by omega]
    simp [hb, show ¬ b < 63 - r by omega, show b - (63 - r) < 64 by omega, show ¬ b - (63 - r) < 1 by omega]

theorem bitsAt_bit (hc : Ours c) (h : RowSuits c k widths t) (hp : p.toNat ≤ stop c) {b : ℕ} (hb : b < 64) :
    (bitsAt c k t p).getLsbD b = (2 * wordsValue k c.W (t * c.stride) / 2 ^ p.toNat).testBit b := by
  rw [stop] at hp
  rw [bitsAt, fetch_bit _ _ _ hb, words_short hc h, Nat.testBit_div_two_pow]
  split
  · rw [doubled_bit (by omega) (by omega)]; congr 1; omega
  · rw [doubled_bit (by omega) (by omega)]; congr 1; omega

theorem changes_bit (v : W) (j : ℕ) : (changes v).getLsbD j = (decide (j < 31) && (v.getLsbD j ^^ v.getLsbD (j + 1))) := by
  have : (0x7fffffff : W).getLsbD j = decide (j < 31) := Nat.testBit_two_pow_sub_one 31 j
  rw [changes, BitVec.getLsbD_and, this, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_comm 1, Bool.and_comm]

theorem tz_spec (f : ℕ) {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 ^ f) :
    tzAux f x < f ∧ x.testBit (tzAux f x) = true ∧ ∀ j < tzAux f x, x.testBit j = false := by
  induction f generalizing x with
  | zero => omega
  | succ f ih =>
    rw [tzAux]
    split
    · exact ⟨by omega, by simpa, nofun⟩
    · obtain ⟨a, b, d⟩ := ih (x := x / 2) (by omega) (by rw [pow_succ] at hx; omega)
      refine ⟨by omega, by rwa [Nat.add_comm, Nat.testBit_succ], fun j hj => ?_⟩
      cases j with
      | zero => simp [Nat.testBit_zero]; omega
      | succ j => rw [Nat.testBit_succ]; exact d j (by omega)

theorem lowest_spec {v : W} (h : v ≠ 0) :
    v.getLsbD (lowest v).toNat = true ∧ ∀ j < (lowest v).toNat, v.getLsbD j = false := by
  obtain ⟨a, b⟩ := tz_spec 64 (x := v.toNat) (fun e => h (BitVec.eq_of_toNat_eq e)) v.isLt
  have : (lowest v).toNat = tzAux 64 v.toNat := by
    rw [lowest, Op.eval, BitVec.toNat_ofNat]; omega
  rw [this]; exact b

/-! ## The word of a step -/

theorem field (y : W) {m : ℕ} (hm : m ≤ 8) : (y &&& .ofNat 64 ((2 ^ m - 1) * 2 ^ 16)).toNat = y.toNat / 2 ^ 16 % 2 ^ m * 2 ^ 16 := by
  have : (2 ^ m - 1) * 2 ^ 16 < 2 ^ 64 := by
    have : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 16 ≤ j
  · simp [h, Bool.and_comm]
  · simp [h]

theorem tag_eq (signs : W) (ht : t < 4) (b : Bool) :
    (mask b &&& 0x1000000 ^^^ tagOf signs t).toNat = 2 ^ 24 * (2 ^ 16 + t * 2 ^ 8 + (b != signs.getLsbD t).toNat) := by
  have : signs >>> t &&& 1 = .ofNat 64 (signs.getLsbD t).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    change _ &&& 1 = _
    rw [Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (signs.toNat / 2 ^ t) with e | e <;> simp [e]
  rw [tagOf, this]
  interval_cases t <;> cases b <;> cases signs.getLsbD _ <;> decide

theorem element_eq {z v w : W} {x : ℕ} (ht : t < 4) (w5 : 5 ≤ w.toNat) (w10 : w.toNat ≤ 10) (hz : z.toNat < 31) (hp : p.toNat + z.toNat < 2 ^ 15)
    (hv : ∀ b, z.toNat + b < 64 → v.getLsbD (z.toNat + b) = x.testBit b) (h : x % 2 ≠ x / 2 % 2) :
    element p z v w (maskOf w) (tagOf signs t) = keyed ⟨p.toNat + z.toNat, t, (windowDigit w.toNat x).natAbs / 2,
      decide (windowDigit w.toNat x < 0) != signs.getLsbD t⟩ := by
  obtain ⟨h1, h2⟩ := window_parts (w := w.toNat) (by omega) h
  have hu : (v >>> (z.toNat % 64)).toNat % 2 ^ 11 = x % 2 ^ 11 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.mod_eq_of_lt (by omega)]
    by_cases hj : j < 11
    · rw [← hv j (by omega), ← BitVec.getLsbD_ushiftRight]; rfl
    · simp [hj]
  have hb : ((v >>> (z.toNat % 64)) >>> (w.toNat % 64)).getLsbD 0 = x.testBit w.toNat := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero,
      hv _ (by omega)]
  have hm : maskOf w = .ofNat 64 ((2 ^ (w.toNat - 2) - 1) * 2 ^ 16) := by
    have : (w - 2).toNat % 64 = w.toNat - 2 := by rw [BitVec.toNat_sub]; change (2 ^ 64 - 2 + _) % _ % _ = _; omega
    rw [maskOf, this]
    generalize w.toNat = a at *
    interval_cases a <;> decide
  have hi : (((v >>> (z.toNat % 64)) <<< 14 ^^^ mask (x.testBit w.toNat)) &&& maskOf w).toNat = (windowDigit w.toNat x).natAbs / 2 * 2 ^ 16 := by
    rw [hm, field _ (by omega), h2]
    generalize v >>> (z.toNat % 64) = u at hu
    congr 1
    have lt := u.isLt
    cases x.testBit w.toNat
    · rw [show mask false = 0#64 from rfl, BitVec.xor_zero, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      generalize w.toNat = a at *
      interval_cases a <;> simp only [Nat.reducePow, Nat.reduceSub, Bool.false_eq_true, ite_false] at * <;> omega
    · rw [mask, ite_eq_left rfl, BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      generalize w.toNat = a at *
      interval_cases a <;> simp only [Nat.reducePow, Nat.reduceSub, ite_true] at * <;> omega
  have lt : (windowDigit w.toNat x).natAbs / 2 < 2 ^ 8 := by
    have a : x / 4 % 2 ^ (w.toNat - 2) < 2 ^ (w.toNat - 2) := Nat.mod_lt _ (by positivity)
    have : 2 ^ (w.toNat - 2) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [h2]; split <;> omega
  have hq : ((p + z) <<< 48).toNat = 2 ^ 48 * (p.toNat + z.toNat) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [element]
  rw [hb, BitVec.or_assoc, BitVec.toNat_or, BitVec.toNat_or, hi, hq, tag_eq signs ht, keyed, BitVec.toNat_ofNat,
    show decide (windowDigit w.toNat x < 0) = x.testBit w.toNat by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact h1]
  have bl := Bool.toNat_le (x.testBit w.toNat != signs.getLsbD t)
  simp only
  generalize (windowDigit w.toNat x).natAbs / 2 = a at *
  generalize (x.testBit w.toNat != signs.getLsbD t).toNat = b at *
  have e1 : a * 2 ^ 16 ||| 2 ^ 24 * (2 ^ 16 + t * 2 ^ 8 + b) = 2 ^ 24 * (2 ^ 16 + t * 2 ^ 8 + b) + a * 2 ^ 16 := by
    rw [Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  have e2 : 2 ^ 48 * (p.toNat + z.toNat) ||| (2 ^ 24 * (2 ^ 16 + t * 2 ^ 8 + b) + a * 2 ^ 16) =
      2 ^ 48 * (p.toNat + z.toNat) + (2 ^ 24 * (2 ^ 16 + t * 2 ^ 8 + b) + a * 2 ^ 16) :=
    (Nat.two_pow_add_eq_or_of_lt (by omega) _).symm
  rw [e1, e2]
  omega

/-! ## The invariant -/

theorem Row.start (_hc : Ours c) : Row c k widths signs t 0 0 1 [] :=
  ⟨Nat.zero_le _, by simp, rfl, by simp [rowSteps]⟩

/-- The index of the word is in range without the mask. -/
theorem Row.place (hc : Ours c) (r : Row c k widths signs t i p n done) :
    (p >>> 6 &&& .ofNat 64 (c.stride - 1)).toNat = p.toNat / 64 ∧ p.toNat / 64 ≤ c.W := by
  have := r.le
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rcases hc with rfl | rfl
  · change p.toNat ≤ 400 at this
    exact ⟨(Nat.and_two_pow_sub_one_eq_mod _ 3).trans (by omega), by change _ ≤ 6; omega⟩
  · change p.toNat ≤ 592 at this
    exact ⟨(Nat.and_two_pow_sub_one_eq_mod _ 4).trans (by omega), by change _ ≤ 9; omega⟩

theorem twice_lt (hc : Ours c) (h : RowSuits c k widths t) : 2 * wordsValue k c.W (t * c.stride) < 2 ^ (c.bits + 1) := by
  rw [words_short hc h, pow_succ]; have := h.2.1; omega

theorem rowSteps_length (hc : Ours c) (h : RowSuits c k widths t) : (rowSteps c k widths signs t).length ≤ 105 := by
  have a := (booth_bounds (w := (widthOf widths t).toNat) (t := t) (neg := signs.getLsbD t) (by have := h.2.2.1; omega) 0
    (twice_lt hc h)).2
  have := hc.sizes
  have b := h.2.2
  rw [rowSteps]
  generalize (boothSteps ..).length = l at *
  by_contra
  have : 106 * (widthOf widths t).toNat ≤ l * (widthOf widths t).toNat := Nat.mul_le_mul_right _ (by omega)
  omega

theorem low7 (h : n.toNat < 128) : (n &&& 127).toNat = n.toNat := by
  rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 7).trans (by omega)

theorem Row.digit (hc : Ours c) (h : RowSuits c k widths t) (r : Row c k widths signs t i p n done)
    (hv : changes (bitsAt c k t p) ≠ 0) :
    let v := bitsAt c k t p
    let z := lowest (changes v)
    ∃ s, element p z v (widthOf widths t) (maskOf (widthOf widths t)) (tagOf signs t) = keyed s ∧
      (n &&& 127).toNat = 1 + done.length ∧ done.length < 126 ∧ z.toNat < 31 ∧
      Row c k widths signs t (i + 1) (p + widthOf widths t + z) (n + 1) (done ++ [s]) := by
  intro v z
  obtain ⟨z1, z0⟩ := lowest_spec hv
  change (changes v).getLsbD z.toNat = true at z1
  change ∀ j < z.toNat, (changes v).getLsbD j = false at z0
  have bit := fun b hb => bitsAt_bit (b := b) hc h r.le hb
  change ∀ b < 64, v.getLsbD b = _ at bit
  have lt := twice_lt hc h
  have rest := r.rest
  have len := rowSteps_length (signs := signs) hc h
  have ⟨w5, w10⟩ := h.2.2
  have ⟨s1, s2, s3, _⟩ := hc.sizes
  have le := r.le
  generalize hX : 2 * wordsValue k c.W (t * c.stride) = X at bit lt rest
  rw [changes_bit, Bool.and_eq_true, decide_eq_true_iff] at z1
  obtain ⟨hz, z1⟩ := z1
  rw [booth_skip (by omega) z.toNat fun j hj => by
    have := z0 j hj
    rw [changes_bit, bit _ (by omega), bit _ (by omega), decide_eq_true (by omega : j < 31)] at this
    simpa using this] at rest
  rw [bit _ (by omega), bit _ (by omega)] at z1
  have top : p.toNat + z.toNat ≤ c.bits := by
    by_contra
    have f : ∀ j, z.toNat ≤ j → (X / 2 ^ p.toNat).testBit j = false := fun j hj => by
      rw [Nat.testBit_div_two_pow]
      exact Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [f _ le_rfl, f _ (by omega)] at z1
    cases z1
  have hb : ∀ b, z.toNat + b < 64 → v.getLsbD (z.toNat + b) = (X / 2 ^ p.toNat / 2 ^ z.toNat).testBit b := fun b hb => by
    rw [bit _ hb, Nat.testBit_div_two_pow (i := b), Nat.add_comm]
  have odd : X / 2 ^ p.toNat / 2 ^ z.toNat % 2 ≠ X / 2 ^ p.toNat / 2 ^ z.toNat / 2 % 2 := by
    rw [← Nat.zero_add z.toNat, Nat.add_right_comm, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow, Nat.testBit_succ,
      Nat.testBit_zero, Nat.testBit_zero] at z1
    intro e
    rw [e] at z1
    simp at z1
  rw [boothSteps_step (by omega), ite_eq_right odd] at rest
  have dl : done.length < 105 := by
    rw [rest, List.length_append, List.length_cons] at len; omega
  have cn := r.count
  have np : (p + widthOf widths t + z).toNat = p.toNat + z.toNat + (widthOf widths t).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  have far := r.far
  refine ⟨_, element_eq h.1 w5 w10 hz (by omega) hb odd, by rw [low7 (by omega), cn], by omega, hz, ?_, ?_, ?_, ?_⟩
  · rw [np, stop]; omega
  · rw [np]; omega
  · rw [BitVec.toNat_add, List.length_append]; change (_ + 1) % _ = _; simp only [List.length_singleton]; omega
  · rw [rest, np, List.append_assoc, List.singleton_append, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, hX]

theorem Row.blank (hc : Ours c) (h : RowSuits c k widths t) (r : Row c k widths signs t i p n done)
    (hv : changes (bitsAt c k t p) = 0) : Row c k widths signs t (i + 1) (skip c p) n done := by
  have ⟨s1, s2, s3, _⟩ := hc.sizes
  have le := r.le
  have far := r.far
  have e : (skip c p).toNat = min (p.toNat + 31) (stop c) := by
    rw [stop] at *
    rw [skip, stop]
    split
    · rw [BitVec.toNat_add]; change (_ + 31) % _ = _; omega
    · rw [BitVec.toNat_ofNat]; omega
  refine ⟨by omega, by omega, r.count, ?_⟩
  rw [r.rest, booth_skip (by have := h.2.2.1; omega) ((skip c p).toNat - p.toNat) fun j hj => by
    have := congrArg (·.getLsbD j) hv
    simp only [changes_bit] at this
    rw [bitsAt_bit hc h le (by omega), bitsAt_bit hc h le (by omega), decide_eq_true (by omega : j < 31)] at this
    simpa using this]
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]

/-- The loop is left when both positions are at the stop, or after 126 turns. -/
theorem Row.finished (hc : Ours c) (h : RowSuits c k widths t) (r : Row c k widths signs t i p n done)
    (e : p.toNat = stop c ∨ 126 ≤ i) : done = rowSteps c k widths signs t ∧ (n &&& 127).toNat = 1 + done.length ∧ done.length ≤ 126 := by
  have ⟨s1, s2, s3, _⟩ := hc.sizes
  have le := r.le
  have far := r.far
  have cn := r.count
  have len := rowSteps_length (signs := signs) hc h
  have e : p.toNat = 64 * c.W + 16 := by rw [stop] at *; omega
  have rest := r.rest
  rw [Nat.div_eq_of_lt ((twice_lt hc h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))), booth_zero, List.append_nil] at rest
  rw [rest] at len
  exact ⟨rest.symm, by rw [low7 (by omega), cn], by omega⟩

theorem both_stopped (hc : Ours c) {p q : W} (hp : p.toNat ≤ stop c) (hq : q.toNat ≤ stop c) :
    p + q = .ofNat 64 (2 * stop c) ↔ p.toNat = stop c ∧ q.toNat = stop c := by
  have := hc.sizes
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_ofNat, stop] at *
  omega

theorem keyed_toNat {s : PosStep} (h : Fits s) :
    (keyed s).toNat = s.pos * 2 ^ 48 + 2 ^ 40 + s.table * 2 ^ 32 + s.neg.toNat * 2 ^ 24 + s.index * 2 ^ 16 := by
  have := Bool.toNat_le s.neg
  obtain ⟨_, _, _⟩ := h
  rw [keyed, BitVec.toNat_ofNat]; omega

theorem keyed_lt {a b : PosStep} (ha : Fits a) (hb : Fits b) (h : a.pos < b.pos ∨ a.pos = b.pos ∧ a.table < b.table) :
    (keyed a).toNat < (keyed b).toNat := by
  have := Bool.toNat_le a.neg
  rw [keyed_toNat ha, keyed_toNat hb]
  obtain ⟨_, _, _⟩ := ha
  omega

theorem rowSteps_fits (hc : Ours c) (h : RowSuits c k widths t) :
    ∀ s ∈ rowSteps c k widths signs t, s.table = t ∧ s.pos ≤ c.bits ∧ s.index < 2 ^ ((widthOf widths t).toNat - 2) := fun s hs =>
  have a := (boothSteps_spec (by have := h.2.2.1; omega) t (signs.getLsbD t)).1 s hs
  ⟨a.1, by have := (booth_bounds (by have := h.2.2.1; omega) 0 (twice_lt hc h)).1 s hs; omega, a.2⟩

theorem rowSteps_ordered (hc : Ours c) (h : RowSuits c k widths t) :
    Ordered (rowSteps c k widths signs t) ∧ (rowSteps c k widths signs t).length ≤ 126 ∧ ∀ s ∈ rowSteps c k widths signs t, s.table = t := by
  have f : ∀ s ∈ rowSteps c k widths signs t, Fits s := fun s hs => by
    obtain ⟨a, b, d⟩ := rowSteps_fits hc h s hs
    have := hc.sizes
    have : 2 ^ ((widthOf widths t).toNat - 2) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by have := h.2.2.2; omega)
    exact ⟨by omega, a ▸ h.1, by omega⟩
  exact ⟨⟨f, (booth_from (by have := h.2.2.1; omega) _ _).2.imp_of_mem fun ha hb e => keyed_lt (f _ ha) (f _ hb) (.inl e)⟩,
    (rowSteps_length hc h).trans (by decide), fun s hs => (rowSteps_fits hc h s hs).1⟩

end NistP.Vartime.Recode
