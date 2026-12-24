import Mathlib
/-! # The rows that compute w1 from its planes, on 64-bit words

This module defines, on 64-bit words, two kinds of generic AND rows of the slot circuit and the word of w1 that is
hashed for the challenge (section 2 of specs/aggregate-inner-proof.md). The rows read the planes of k', x and h and a
word of carries. The module reads every word as 16 nibbles and proves that the rows and the word of w1 act nibble by nibble. On one nibble it proves soundness:
the two rows force k' = 0 where x = 1, and they fix
the value of w1 from k' and h alone. It also proves completeness: if x = 1 implies k' = 0, the honest carries satisfy
both rows and are the only carries that satisfy the first row. -/

namespace Aggregate.Circuit.Compact

/-- `W` is a 64-bit word, as a bit vector of length 64. -/
abbrev W := BitVec 64

/-- `N0` is the word 0x1111111111111111. It has bit 0 of every nibble set and is the mask of the lowest plane. -/
def N0 : W := 0x1111111111111111#64
/-- `N2` is the word 0x2222222222222222, which is 2 times `N0`. It has bit 1 of every nibble set. -/
def N2 : W := 0x2222222222222222#64
/-- `N3` is the word 0x3333333333333333, which is 3 times `N0`. It has bits 0 and 1 of every nibble set. -/
def N3 : W := 0x3333333333333333#64
/-- `N4` is the word 0x4444444444444444, which is 4 times `N0`. It has bit 2 of every nibble set. -/
def N4 : W := 0x4444444444444444#64
/-- `N7` is the word 0x7777777777777777, which is 7 times `N0`. It has bits 0 to 2 of every nibble set. -/
def N7 : W := 0x7777777777777777#64
/-- `N8` is the word 0x8888888888888888, which is 8 times `N0`. It has bit 3 of every nibble set. -/
def N8 : W := 0x8888888888888888#64

/-- The word `j`, the bitwise complement of `J`. It is `J` XOR the all-ones word. -/
def gJ (J : W) : W := J ^^^ 0xffffffffffffffff#64
/-- The word `M` AND `N2`. It keeps bit 1 of each nibble of `M`, the bit `x`. -/
def gX (M : W) : W := M &&& N2
/-- The word `C` AND `N8`. It keeps bit 3 of each nibble of `C`, the bit `g`. -/
def gXH (C : W) : W := C &&& N8
/-- The carry-in word. On each nibble, bit 0 is 1 + k'_0 + h + g, and bits 1 to 3 are the carries in bits 0 to 2 of `C`,
moved up by one. -/
def gCin (M C : W) : W :=
  (C &&& N7).rotateLeft 1 ^^^ (M &&& N0) ^^^ (M &&& N4).rotateLeft 62 ^^^ N0 ^^^ (gXH C).rotateLeft 61
/-- The AND of the two input expressions of the first row. On each nibble, bit t < 3 is bit t of `j` AND bit t of the
carry-in word, and bit 3 is x AND h. -/
def row1And (J M C : W) : W :=
  ((gJ J &&& N7) ^^^ (gX M).rotateLeft 2) &&& ((gCin M C &&& N7) ^^^ (M &&& N4).rotateLeft 1)
/-- The first row holds when `row1And J M C` equals `C`. Each carry is then the previous carry-in gated by a bit of `j`,
and `g` is x AND h. -/
def Row1 (J M C : W) : Prop := row1And J M C = C
/-- The word that holds `x` in bits 0 and 1 of each nibble of `M`. It is `gX M` rotated right by one, XOR `gX M`. -/
def gA (M : W) : W := (gX M).rotateLeft 63 ^^^ gX M
/-- The word that holds 1 + c3 in bit 0 and 1 + j_3 in bit 1 of each nibble. Here c3 is bit 2 of a nibble of `C` and j_3
is bit 3 of a nibble of `j`. -/
def gB (J C : W) : W := (C &&& N4).rotateLeft 62 ^^^ (gJ J &&& N8).rotateLeft 62 ^^^ N3
/-- The AND of the two input expressions of the second row, which serves two triples of words. Bits 0 and 1 of each nibble
hold x (1 + c3) and x (1 + j_3) for the first triple, and bits 2 and 3 hold them for the second. -/
def row2And (J0 M0 C0 J1 M1 C1 : W) : W :=
  (gA M0 ^^^ (gA M1).rotateLeft 2) &&& (gB J0 C0 ^^^ (gB J1 C1).rotateLeft 2)
/-- The second row holds when `row2And J0 M0 C0 J1 M1 C1` is zero. On each nibble of both triples this says x (1 + c3) = 0
and x (1 + j_3) = 0. -/
def Row2 (J0 M0 C0 J1 M1 C1 : W) : Prop := row2And J0 M0 C0 J1 M1 C1 = 0#64
/-- The lane of w1 that enters the hash. It is `j` XOR the carry-in word XOR `g` copied to all four bits of each nibble. -/
def gW1 (J M C : W) : W :=
  gJ J ^^^ gCin M C ^^^ (gXH C).rotateLeft 61 ^^^ (gXH C).rotateLeft 62 ^^^ (gXH C).rotateLeft 63 ^^^ gXH C

/-- `Nib` is a nibble of four bits. The fields `b0`, `b1`, `b2` and `b3` hold bits 0, 1, 2 and 3, lowest first. -/
structure Nib where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
deriving DecidableEq

/-- `nib w e` is nibble `e` of the word `w`. It holds bits 4 e to 4 e + 3 of `w`, lowest first. -/
def nib (w : W) (e : Fin 16) : Nib :=
  ⟨w.getLsbD (4 * e), w.getLsbD (4 * e + 1), w.getLsbD (4 * e + 2), w.getLsbD (4 * e + 3)⟩

theorem eq_iff_nib (a b : W) : a = b ↔ ∀ e, nib a e = nib b e := by
  constructor
  · rintro rfl e; rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h ⟨i / 4, by omega⟩
    simp only [nib, Nib.mk.injEq] at this
    obtain ⟨h0, h1, h2, h3⟩ := this
    have : i = 4 * (i / 4) ∨ i = 4 * (i / 4) + 1 ∨ i = 4 * (i / 4) + 2 ∨ i = 4 * (i / 4) + 3 := by omega
    rcases this with e | e | e | e <;> rw [e] <;> assumption

/-- Bit 0 of the carry-in on one nibble, 1 + k'_0 + h + g over GF(2). Here k'_0 and h are bits 0 and 2 of `M`, and g is
bit 3 of `C`. -/
def nCin0 (M C : Nib) : Bool := xor (xor (xor true M.b0) M.b2) C.b3
/-- The first row on one nibble. The carries are c1 = j_0 cin_0, c2 = j_1 c1 and c3 = j_2 c2, where j is the complement of
`J`, and g = x h. -/
def nRow1 (J M C : Nib) : Prop :=
  C.b0 = (!J.b0 && nCin0 M C) ∧ C.b1 = (!J.b1 && C.b0) ∧ C.b2 = (!J.b2 && C.b1) ∧ C.b3 = (M.b1 && M.b2)
/-- The second row on one nibble. It requires x (1 + c3) = 0 and x (1 + j_3) = 0, where j_3 is the complement of bit 3 of
`J`. -/
def nRow2 (J M C : Nib) : Prop := (M.b1 && !C.b2) = false ∧ (M.b1 && !(!J.b3)) = false
/-- The w1 nibble, j + cin + g (1, 1, 1, 1) bitwise over GF(2). Here cin is (`nCin0 M C`, c1, c2, c3) and j is the
complement of `J`. -/
def nW1 (J M C : Nib) : Nib :=
  ⟨xor (xor (!J.b0) (nCin0 M C)) C.b3, xor (xor (!J.b1) C.b0) C.b3,
   xor (xor (!J.b2) C.b1) C.b3, xor (xor (!J.b3) C.b2) C.b3⟩
/-- The honest carry nibble for given `J` and `M`. It sets g = x h, c1 = j_0 (1 + k'_0 + h + g), c2 = j_1 c1 and c3 = j_2
c2. -/
def nFill (J M : Nib) : Nib :=
  let g := M.b1 && M.b2
  let c1 := !J.b0 && xor (!(xor M.b0 M.b2)) g
  let c2 := !J.b1 && c1
  ⟨c1, c2, !J.b2 && c2, g⟩

instance (J M C : Nib) : Decidable (nRow1 J M C) := by unfold nRow1; infer_instance
instance (J M C : Nib) : Decidable (nRow2 J M C) := by unfold nRow2; infer_instance

set_option maxHeartbeats 4000000 in
theorem nib_row1_lhs (J M C : W) (e : Fin 16) :
    nib (row1And J M C) e =
      ⟨!(nib J e).b0 && nCin0 (nib M e) (nib C e), !(nib J e).b1 && (nib C e).b0,
       !(nib J e).b2 && (nib C e).b1, (nib M e).b1 && (nib M e).b2⟩ := by
  fin_cases e <;>
  simp [row1And, nib, nCin0, gJ, gX, gXH, gCin, N0, N2, N4, N7, N8, BitVec.getLsbD_rotateLeft,
    -BitVec.getLsbD_eq_getElem, Bool.xor_comm]

set_option maxHeartbeats 4000000 in
theorem nib_row2_lhs (J0 M0 C0 J1 M1 C1 : W) (e : Fin 16) :
    nib (row2And J0 M0 C0 J1 M1 C1) e =
      ⟨(nib M0 e).b1 && !(nib C0 e).b2, (nib M0 e).b1 && !(!(nib J0 e).b3),
       (nib M1 e).b1 && !(nib C1 e).b2, (nib M1 e).b1 && !(!(nib J1 e).b3)⟩ := by
  fin_cases e <;>
  simp [row2And, nib, gJ, gX, gA, gB, N2, N3, N4, N8, BitVec.getLsbD_rotateLeft, -BitVec.getLsbD_eq_getElem]

set_option maxHeartbeats 4000000 in
theorem nib_w1 (J M C : W) (e : Fin 16) : nib (gW1 J M C) e = nW1 (nib J e) (nib M e) (nib C e) := by
  fin_cases e <;>
  simp [nib, nW1, nCin0, gW1, gJ, gXH, gCin, N0, N4, N7, N8, BitVec.getLsbD_rotateLeft,
    -BitVec.getLsbD_eq_getElem, Bool.xor_comm]

theorem nib_zero (e : Fin 16) : nib 0#64 e = ⟨false, false, false, false⟩ := by simp [nib]

theorem row1_iff (J M C : W) : Row1 J M C ↔ ∀ e, nRow1 (nib J e) (nib M e) (nib C e) := by
  unfold Row1
  rw [eq_iff_nib]
  refine forall_congr' fun e => ?_
  rw [nib_row1_lhs]
  unfold nRow1
  generalize nib C e = c
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [Nib.mk.injEq, eq_comm]

theorem row2_iff (J0 M0 C0 J1 M1 C1 : W) :
    Row2 J0 M0 C0 J1 M1 C1 ↔
      (∀ e, nRow2 (nib J0 e) (nib M0 e) (nib C0 e)) ∧ (∀ e, nRow2 (nib J1 e) (nib M1 e) (nib C1 e)) := by
  unfold Row2
  rw [eq_iff_nib, ← forall_and]
  refine forall_congr' fun e => ?_
  rw [nib_row2_lhs, nib_zero]
  unfold nRow2
  simp only [Nib.mk.injEq, and_assoc]

/-- `Nib.val a` is the value of the nibble `a` as a natural number. It equals b0 + 2 b1 + 4 b2 + 8 b3, where each field of
`a` counts as 0 or 1. -/
def Nib.val (a : Nib) : ℕ := a.b0.toNat + 2 * a.b1.toNat + 4 * a.b2.toNat + 8 * a.b3.toNat
/-- `nK J M` is the value of k' on one coefficient, as a natural number below 32. It is the bit `M.b0`, read as 0 or 1,
plus 2 times `J.val`. So `M.b0` holds bit 0 of k', and the nibble `J` holds bits 1 to 4 of k'. -/
def nK (J M : Nib) : ℕ := M.b0.toNat + 2 * J.val

theorem nib_sound : ∀ J M C : Nib, nRow1 J M C → nRow2 J M C →
    (M.b1 = true → nK J M = 0) ∧
    (nW1 J M C).val = ((31 - nK J M) / 2 + (xor (decide ((31 - nK J M) % 2 = 1)) M.b2).toNat) % 16 := by
  rintro ⟨j0, j1, j2, j3⟩ ⟨m0, m1, m2, m3⟩ ⟨c0, c1, c2, c3⟩
  revert j0 j1 j2 j3 m0 m1 m2 m3 c0 c1 c2 c3
  decide +kernel

theorem nib_complete : ∀ J M : Nib, (M.b1 = true → nK J M = 0) →
    nRow1 J M (nFill J M) ∧ nRow2 J M (nFill J M) ∧ ∀ C, nRow1 J M C → C = nFill J M := by
  rintro ⟨j0, j1, j2, j3⟩ ⟨m0, m1, m2, m3⟩ h
  refine ⟨?_, ?_, ?_⟩
  · revert j0 j1 j2 j3 m0 m1 m2 m3; decide +kernel
  · revert j0 j1 j2 j3 m0 m1 m2 m3; decide +kernel
  · rintro ⟨c0, c1, c2, c3⟩
    revert j0 j1 j2 j3 m0 m1 m2 m3 c0 c1 c2 c3
    decide +kernel

end Aggregate.Circuit.Compact
