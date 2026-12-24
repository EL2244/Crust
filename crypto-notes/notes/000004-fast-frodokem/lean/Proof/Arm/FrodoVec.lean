import Proof.Model.Arm.Ops
import Proof.Common.Lanes8x16

/-!
# The lanes of the vector instructions of FrodoKEM's routines

`laneB`, `lane8`, `laneS` and `laneD` are the lanes of 8, 16, 32 and 64 bits of a vector. The lemmas
give a lane of what an instruction leaves, in the term that the model's definition has, by the lanes
of its operands.
-/

namespace FrodoAsm.Arm

/-- Lane `j` of sixteen lanes of 8 bits. -/
abbrev laneB (x : BitVec 128) (j : Nat) : BitVec 8 := bits_at x (8 * j) 8

/-- Lane `j` of four lanes of 32 bits. -/
abbrev laneS (x : BitVec 128) (j : Nat) : BitVec 32 := bits_at x (32 * j) 32

/-- Lane `j` of two lanes of 64 bits. -/
abbrev laneD (x : BitVec 128) (j : Nat) : BitVec 64 := bits_at x (64 * j) 64

/-- A property of the numbers below `n + 1`, from the last and those below it. -/
private theorem below_succ {P : Nat → Prop} {n : Nat} (h : ∀ j, j < n → P j) (hn : P n) :
    ∀ j, j < n + 1 → P j := fun j hj =>
  (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun e => e ▸ hn

/-- No number is below zero. -/
private theorem below_zero {P : Nat → Prop} : ∀ j, j < 0 → P j := fun _ h => nomatch h

/-- The proof of a lemma of an instruction that moves lanes: at each lane, the field of the joins
and fields of the definition. -/
local macro "move_lanes" : tactic =>
  `(tactic| (
    repeat' (first | exact below_zero | refine below_succ ?_ ?_)
    all_goals
      simp (disch := decide) only [transpose, unzip,
        laneB, lane8, laneS, laneD, bits_at_of_lanes_inside, bits_at_join_low,
        bits_at_join_high, bits_at_bits_at, bits_at_self, Nat.reduceMul, Nat.reduceAdd,
        Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]))

/-! ## A vector by its lanes -/

/-- Two vectors with the same lanes of `w` bits are equal. -/
private theorem ext_lanes {w k : Nat} (hw : w * k = 128) {x y : BitVec 128}
    (h : ∀ j, j < k → (bits_at x (w * j) w : BitVec w) = bits_at y (w * j) w) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at hw
  have hj : i / w < k := Nat.div_lt_of_lt_mul (by omega)
  have hb := congrArg (fun v => v.getLsbD (i % w)) (h (i / w) hj)
  simpa [Nat.mod_lt i hw0, Nat.div_add_mod] using hb

theorem laneD_ext {x y : BitVec 128} (h : ∀ j, j < 2 → laneD x j = laneD y j) : x = y :=
  ext_lanes (w := 64) rfl h

/-- The low half of a lane of 32 bits. -/
theorem lane8_even (x : BitVec 128) (j : Nat) : lane8 x (2 * j) = (laneS x j).setWidth 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show 16 * (2 * j) = 32 * j by omega, show i < 32 by omega]

/-- A byte of a lane of 32 bits. -/
theorem sbyte_laneS (x : BitVec 128) (j i : Nat) (hi : i < 4) :
    sbyte (laneS x j) i = (laneB x (4 * j + i)).toInt := by
  rw [sbyte, laneS, bits_at_bits_at _ _ _ _ (by omega), laneB,
    show 32 * j + 8 * i = 8 * (4 * j + i) by omega]

/-! ## Functions of each lane -/

theorem laneS_both4 (f : BitVec 32 → BitVec 32 → BitVec 32) (x y : BitVec 128) (j : Nat)
    (hj : j < 4) : laneS (both4 f x y) j = f (laneS x j) (laneS y j) :=
  bits_at_both4 f x y (Nat.le_refl 128) j hj

theorem laneD_both2 (f : BitVec 64 → BitVec 64 → BitVec 64) (x y : BitVec 128) (j : Nat)
    (hj : j < 2) : laneD (both2 f x y) j = f (laneD x j) (laneD y j) :=
  bits_at_both2 f x y (Nat.le_refl 128) j hj

theorem laneS_each4 (f : BitVec 32 → BitVec 32) (x : BitVec 128) (j : Nat) (hj : j < 4) :
    laneS (each4 f x) j = f (laneS x j) :=
  bits_at_each4 f x (Nat.le_refl 128) j hj

theorem laneD_each2 (f : BitVec 64 → BitVec 64) (x : BitVec 128) (j : Nat) (hj : j < 2) :
    laneD (each2 f x) j = f (laneD x j) :=
  bits_at_each2 f x (Nat.le_refl 128) j hj

/-- A field of an exclusive or. -/
theorem bits_at_eor {n r : Nat} (x y : BitVec n) (p w : Nat) :
    (bits_at (x ^^^ y) p w : BitVec r) = bits_at x p w ^^^ bits_at y p w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < w <;> simp [hi, h]

/-- A lane of a complement. -/
theorem bits_at_not_lane {n w : Nat} (x : BitVec n) (p : Nat) (h : p + w ≤ n) :
    (bits_at (~~~x) p w : BitVec w) = ~~~(bits_at x p w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show p + i < n by omega]

/-- A lane of a word of 32 bits in every lane. -/
theorem laneS_duplicate (d : BitVec 32) (j : Nat) (hj : j < 4) :
    laneS (replicate_to d) j = d := by
  have hz : 32 * j % 32 = 0 := Nat.mul_mod_right 32 j
  rw [laneS, bits_at_duplicate d (32 * j) 32 (by omega) (by omega), hz]
  exact bits_at_self d

/-! ## Products -/

/-- `MLA` on lanes of 16 bits. -/
theorem lane8_mla (d n m : BitVec 128) (j : Nat) (hj : j < 8) :
    lane8 (both8 ((· + · : BitVec 16 → BitVec 16 → BitVec 16)) d (both8 ((· * · : BitVec 16 → BitVec 16 → BitVec 16)) n m)) j =
      lane8 d j + lane8 n j * lane8 m j := by
  rw [lane8_both8 _ _ _ j hj, lane8_both8 _ _ _ j hj]

/-- `MLA` by element `i`. -/
theorem lane8_mla_element (d n m : BitVec 128) (i j : Nat) (hj : j < 8) :
    lane8 (both8 ((· + · : BitVec 16 → BitVec 16 → BitVec 16)) d
        (both8 ((· * · : BitVec 16 → BitVec 16 → BitVec 16)) n (replicate_to (lane8 m i)))) j =
      lane8 d j + lane8 n j * lane8 m i := by
  rw [lane8_mla _ _ _ j hj, lane8_duplicate _ j hj]

/-- The sums of `SDOT`. -/
theorem laneS_dot (f : BitVec 32 → BitVec 32 → BitVec 32) (d n m : BitVec 128) (j : Nat)
    (hj : j < 4) :
    laneS (both4 ((· + · : BitVec 32 → BitVec 32 → BitVec 32)) d (both4 f n m)) j =
      laneS d j + f (laneS n j) (laneS m j) := by
  rw [laneS_both4 _ _ _ j hj, laneS_both4 _ _ _ j hj]

/-- `SDOT` by element `i`. -/
theorem laneS_dot_element (f : BitVec 32 → BitVec 32 → BitVec 32) (d n m : BitVec 128) (i j : Nat)
    (hj : j < 4) :
    laneS (both4 ((· + · : BitVec 32 → BitVec 32 → BitVec 32)) d (both4 f n (replicate_to (laneS m i)))) j =
      laneS d j + f (laneS n j) (laneS m i) := by
  rw [laneS_dot f _ _ _ j hj, laneS_duplicate _ j hj]

/-- `dot4` of two lanes, by the bytes of the vectors. -/
theorem dot4_lanes (n m : BitVec 128) (a b : Nat) :
    dot4 (laneS n a) (laneS m b) = BitVec.ofInt 32
      ((laneB n (4 * a + 0)).toInt * (laneB m (4 * b + 0)).toInt +
        (laneB n (4 * a + 1)).toInt * (laneB m (4 * b + 1)).toInt +
        (laneB n (4 * a + 2)).toInt * (laneB m (4 * b + 2)).toInt +
        (laneB n (4 * a + 3)).toInt * (laneB m (4 * b + 3)).toInt) := by
  simp (disch := decide) only [dot4, sbyte_laneS]

/-! ## Comparisons -/

theorem ones_if_above_eq {n : Nat} (x y : BitVec n) :
    ones_if_above x y = if x.toNat > y.toNat then -1#n else 0#n := by
  rw [ones_if_above, BitVec.neg_one_eq_allOnes]

/-! ## The halves of a vector, for Keccak -/

theorem laneD_eor (x y : BitVec 128) (j : Nat) : laneD (x ^^^ y) j = laneD x j ^^^ laneD y j :=
  bits_at_eor x y _ _

theorem laneD_and (x y : BitVec 128) (j : Nat) : laneD (x &&& y) j = laneD x j &&& laneD y j :=
  bits_at_and x y _ _

theorem laneD_not (x : BitVec 128) (j : Nat) (hj : j < 2) : laneD (~~~x) j = ~~~(laneD x j) :=
  bits_at_not_lane x _ (by omega)

/-- `BIC`. -/
theorem laneD_bic (n m : BitVec 128) (j : Nat) (hj : j < 2) :
    laneD (n &&& ~~~m) j = laneD n j &&& ~~~(laneD m j) := by
  rw [laneD_and, laneD_not _ j hj]

/-- `BCAX`. -/
theorem laneD_bcax (n m a : BitVec 128) (j : Nat) (hj : j < 2) :
    laneD (n ^^^ (m &&& ~~~a)) j = laneD n j ^^^ (laneD m j &&& ~~~(laneD a j)) := by
  rw [laneD_eor, laneD_bic _ _ j hj]

/-- `RAX1`. -/
theorem laneD_rax1 (n m : BitVec 128) (j : Nat) (hj : j < 2) :
    laneD (rotate_xor n m) j = laneD n j ^^^ (laneD m j).rotateLeft 1 :=
  bits_at_rotate_xor n m j hj

/-- `XAR`. -/
theorem laneD_xar (n m : BitVec 128) (k j : Nat) (hj : j < 2) :
    laneD (xor_rotate k n m) j = (laneD n j ^^^ laneD m j).rotateRight k :=
  bits_at_xor_rotate k n m j hj

/-- `SHL` and then `SRI` by the rest of the width rotate. -/
theorem shift_in_shl (x : BitVec 64) (k : Nat) (h0 : 0 < k) (hk : k < 64) :
    shift_in (64 - k) x ((x <<< k)) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [shift_in, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hk]
  by_cases h : i < k
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge x (64 - k + i) (by omega), show ¬ 64 - k + i < 64 by omega]

/-- The sum of a word and itself, and then `SRI` by 63, rotate by one. -/
theorem shift_in_add (x : BitVec 64) : shift_in 63 x (x + x) = x.rotateLeft 1 := by
  have e : x + x = (x <<< 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [e]
  exact shift_in_shl x 1 (by decide) (by decide)

/-- A half of a word of 64 bits in both halves, by `DUP`. -/
theorem laneD_duplicate (d : BitVec 64) (j : Nat) (hj : j < 2) :
    laneD (replicate_to d) j = d := by
  have hz : 64 * j % 64 = 0 := Nat.mul_mod_right 64 j
  rw [laneD, bits_at_duplicate d (64 * j) 64 (by omega) (by omega), hz]
  exact bits_at_self d

/-- A half of a word of 64 bits in both halves, by `MOVI`. -/
theorem laneD_join_self (d : BitVec 64) : ∀ j, j < 2 → laneD (glue d d) j = d := by
  move_lanes

/-- `INS` of a word of 64 bits in half `i`. -/
theorem laneD_insert (x : BitVec 128) (y : BitVec 64) (i j : Nat) (hi : i < 2) (hj : j < 2) :
    laneD (put_bits x (64 * i) 64 y) j = if j = i then y else laneD x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  simp only [laneD, bits_at, BitVec.setWidth_eq, BitVec.getLsbD_extractLsb', getLsbD_put_bits,
    apply_ite (BitVec.getLsbD · p), hp, show 64 * j + p < 128 by omega, decide_true, Bool.true_and]
  by_cases h : j = i
  · subst h
    simp [hp]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ## Instructions that move lanes -/

/-- `TRN1` of elements of 8 bits. -/
theorem laneB_trn1_b (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 8 0 x y) j =
      if j % 2 = 0 then laneB x j else laneB y (j - 1) := by
  move_lanes

/-- `TRN2` of elements of 8 bits. -/
theorem laneB_trn2_b (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 8 1 x y) j =
      if j % 2 = 0 then laneB x (j + 1) else laneB y j := by
  move_lanes

/-- `UZP1` of elements of 8 bits. -/
theorem laneB_uzp1_b (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (unzip 8 0 x y) j =
      if j < 8 then laneB x (2 * j)
      else laneB y (2 * (j - 8)) := by
  move_lanes

/-- `UZP2` of elements of 8 bits. -/
theorem laneB_uzp2_b (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (unzip 8 1 x y) j =
      if j < 8 then laneB x (2 * j + 1)
      else laneB y (2 * (j - 8) + 1) := by
  move_lanes

/-- `TRN1` of elements of 16 bits. -/
theorem laneB_trn1_h (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 16 0 x y) j =
      if j / 2 % 2 = 0 then laneB x j else laneB y (j - 2) := by
  move_lanes

/-- `TRN2` of elements of 16 bits. -/
theorem laneB_trn2_h (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 16 1 x y) j =
      if j / 2 % 2 = 0 then laneB x (j + 2) else laneB y j := by
  move_lanes

/-- `TRN1` of elements of 16 bits. -/
theorem lane8_trn1_h (x y : BitVec 128) :
    ∀ j, j < 8 → lane8 (transpose 16 0 x y) j =
      if j % 2 = 0 then lane8 x j else lane8 y (j - 1) := by
  move_lanes

/-- `UZP1` of elements of 16 bits. -/
theorem lane8_uzp1_h (x y : BitVec 128) :
    ∀ j, j < 8 → lane8 (unzip 16 0 x y) j =
      if j < 4 then lane8 x (2 * j)
      else lane8 y (2 * (j - 4)) := by
  move_lanes

/-- `TRN1` of elements of 32 bits. -/
theorem laneB_trn1_s (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 32 0 x y) j =
      if j / 4 % 2 = 0 then laneB x j else laneB y (j - 4) := by
  move_lanes

/-- `TRN2` of elements of 32 bits. -/
theorem laneB_trn2_s (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 32 1 x y) j =
      if j / 4 % 2 = 0 then laneB x (j + 4) else laneB y j := by
  move_lanes

/-- `UZP1` of elements of 32 bits. -/
theorem laneB_uzp1_s (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (unzip 32 0 x y) j =
      if j < 8 then laneB x (j / 4 * 8 + j % 4)
      else laneB y ((j - 8) / 4 * 8 + (j - 8) % 4) := by
  move_lanes

/-- `UZP2` of elements of 32 bits. -/
theorem laneB_uzp2_s (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (unzip 32 1 x y) j =
      if j < 8 then laneB x (j / 4 * 8 + 4 + j % 4)
      else laneB y ((j - 8) / 4 * 8 + 4 + (j - 8) % 4) := by
  move_lanes

/-- `TRN1` of elements of 64 bits. -/
theorem laneB_trn1_d (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 64 0 x y) j =
      if j / 8 % 2 = 0 then laneB x j else laneB y (j - 8) := by
  move_lanes

/-- `TRN2` of elements of 64 bits. -/
theorem laneB_trn2_d (x y : BitVec 128) :
    ∀ j, j < 16 → laneB (transpose 64 1 x y) j =
      if j / 8 % 2 = 0 then laneB x (j + 8) else laneB y j := by
  move_lanes

/-- `TRN1` of elements of 64 bits. -/
theorem laneD_trn1_d (x y : BitVec 128) :
    ∀ j, j < 2 → laneD (transpose 64 0 x y) j =
      if j % 2 = 0 then laneD x j else laneD y (j - 1) := by
  move_lanes

/-- `TRN2` of elements of 64 bits. -/
theorem laneD_trn2_d (x y : BitVec 128) :
    ∀ j, j < 2 → laneD (transpose 64 1 x y) j =
      if j % 2 = 0 then laneD x (j + 1) else laneD y j := by
  move_lanes

end FrodoAsm.Arm
