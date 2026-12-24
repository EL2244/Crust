import Proof.Model.Arm.Micro

/-!
# The decoder of aarch64

A class is a set of words, with the parts of each. `dec` reads a word by the first class that has
it. `decode` has the three branches as well.
-/

namespace FrodoAsm.Arm.Term

/-- The words whose bits under mask are value, with the parts of each that has some. -/
structure Class where
  mask : BitVec 32
  value : BitVec 32
  ins : BitVec 32 → Option Ins

/-- The parts of a word in the first class of the list that has the word. -/
def classify : List Class → BitVec 32 → Option Ins
  | [], _ => none
  | c :: cs, w =>
    cond (Nat.beq (Nat.land w.toNat c.mask.toNat) c.value.toNat) (c.ins w) (classify cs w)

/-- The register in the five bits of a word from bit lo. -/
abbrev fld (lo : Nat) (w : BitVec 32) : BitVec 5 := BitVec.extractLsb' lo 5 w

/-- The number 2 ^ 64. -/
abbrev W : Nat := 18446744073709551616

/-- A general register as an operand, 31 being zero. -/
def zsrc (r : BitVec 5) : Src := cond (Nat.beq r.toNat 31) (.c 0) (.x r)

/-- One operation to a vector register. -/
def Ins.vec (d : BitVec 5) (f : FQ) (k : Nat) (a b c : Src) : Ins := ⟨false, [.setq d f k a b c]⟩

/-- One operation to a general register. -/
def Ins.gen (d : BitVec 5) (f : FX) (k : Nat) (a b : Src) : Ins := ⟨false, [.setx d f k a b]⟩

/-- An offset that leaves the base, or that is added to it after the access. -/
inductive Mode where
  | imm | post

/-- The offset of the access from the base. -/
def Mode.at : Mode → BitVec 64 → Nat
  | .imm, o => o.toNat
  | .post, _ => 0

/-- The change of the base after the access. -/
def Mode.back (rn : BitVec 5) : Mode → BitVec 64 → List Micro
  | .imm, _ => []
  | .post, o => [.addc rn rn o.toNat]

/-- A load or a store of one register of `k` bytes. -/
def Ins.one (st : Bool) (p : BitVec 5 → BitVec 5 → Nat → Micro) (k : Nat) (t rn : BitVec 5)
    (m : Mode) (o : BitVec 64) : Ins :=
  ⟨Nat.beq rn.toNat 31, .ev st rn (m.at o) k :: p t rn (m.at o) :: m.back rn o⟩

/-- A load or a store of two registers of `k` bytes each. -/
def Ins.two (st : Bool) (p : BitVec 5 → BitVec 5 → Nat → Micro) (k : Nat) (t u rn : BitVec 5)
    (m : Mode) (o : BitVec 64) : Ins :=
  ⟨Nat.beq rn.toNat 31,
    .ev st rn (m.at o) (2 * k) :: p t rn (m.at o) :: p u rn (m.at o + k) :: m.back rn o⟩

/-- `AESE`. -/
def c_aese : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E284800#32
  ins w := some (.vec (fld 0 w) .aese 0 (.q (fld 0 w)) (.q (fld 5 w)) (.c 0))

/-- `AESMC`. -/
def c_aesmc : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E286800#32
  ins w := some (.vec (fld 0 w) .aesmc 0 (.q (fld 5 w)) (.c 0) (.c 0))

/-- `EOR` of a rotated register. -/
def c_eorx_ror : Class where
  mask := 0xFFE00000#32
  value := 0xCAC00000#32
  ins w := if fld 0 w ≠ 31#5 then
      some (.gen (fld 0 w) .eor (BitVec.extractLsb' 10 6 w).toNat (zsrc (fld 5 w))
        (zsrc (fld 16 w)))
    else none

/-- `BIC` of a rotated register. -/
def c_bicx_ror : Class where
  mask := 0xFFE00000#32
  value := 0x8AE00000#32
  ins w := if fld 0 w ≠ 31#5 then
      some (.gen (fld 0 w) .bic (BitVec.extractLsb' 10 6 w).toNat (zsrc (fld 5 w))
        (zsrc (fld 16 w)))
    else none

/-- `eor` of vectors. -/
def c_eor : Class where
  mask := 0xFFE0FC00#32
  value := 0x6E201C00#32
  ins w := some (.vec (fld 0 w) .eor 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `and` of vectors. -/
def c_and : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E201C00#32
  ins w := some (.vec (fld 0 w) .and 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `add16` of vectors. -/
def c_add16 : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E608400#32
  ins w := some (.vec (fld 0 w) .add16 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `sub16` of vectors. -/
def c_sub16 : Class where
  mask := 0xFFE0FC00#32
  value := 0x6E608400#32
  ins w := some (.vec (fld 0 w) .sub16 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn1b` of vectors. -/
def c_trn1b : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E002800#32
  ins w := some (.vec (fld 0 w) .trn1b 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn2b` of vectors. -/
def c_trn2b : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E006800#32
  ins w := some (.vec (fld 0 w) .trn2b 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn1h` of vectors. -/
def c_trn1h : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E402800#32
  ins w := some (.vec (fld 0 w) .trn1h 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn2h` of vectors. -/
def c_trn2h : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E406800#32
  ins w := some (.vec (fld 0 w) .trn2h 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn1s` of vectors. -/
def c_trn1s : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E802800#32
  ins w := some (.vec (fld 0 w) .trn1s 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn2s` of vectors. -/
def c_trn2s : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E806800#32
  ins w := some (.vec (fld 0 w) .trn2s 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn1d` of vectors. -/
def c_trn1d : Class where
  mask := 0xFFE0FC00#32
  value := 0x4EC02800#32
  ins w := some (.vec (fld 0 w) .trn1d 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `trn2d` of vectors. -/
def c_trn2d : Class where
  mask := 0xFFE0FC00#32
  value := 0x4EC06800#32
  ins w := some (.vec (fld 0 w) .trn2d 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `ADD` of a register shifted left. -/
def c_addr : Class where
  mask := 0xFFE00000#32
  value := 0x8B000000#32
  ins w := if fld 0 w ≠ 31#5 then
      some (.gen (fld 0 w) .add (BitVec.extractLsb' 10 6 w).toNat (zsrc (fld 5 w))
        (zsrc (fld 16 w)))
    else none

/-- `ADD` of an immediate. -/
def c_addi : Class where
  mask := 0xFFC00000#32
  value := 0x91000000#32
  ins w := some ⟨false, [.addc (fld 0 w) (fld 5 w) (BitVec.extractLsb' 10 12 w).toNat]⟩

/-- `SUB` of an immediate. -/
def c_subi : Class where
  mask := 0xFFC00000#32
  value := 0xD1000000#32
  ins w := some ⟨false, [.addc (fld 0 w) (fld 5 w) (W - (BitVec.extractLsb' 10 12 w).toNat)]⟩

/-- `SUBS` of an immediate. -/
def c_subsi : Class where
  mask := 0xFFC00000#32
  value := 0xF1000000#32
  ins w := if fld 0 w ≠ 31#5 then
      some ⟨false, [.cmp (.x (fld 5 w)) (.c (BitVec.extractLsb' 10 12 w).toNat),
        .addc (fld 0 w) (fld 5 w) (W - (BitVec.extractLsb' 10 12 w).toNat)]⟩
    else none

/-- `CMP` of registers. -/
def c_cmpr : Class where
  mask := 0xFFE0FC1F#32
  value := 0xEB00001F#32
  ins w := some ⟨false, [.cmp (zsrc (fld 5 w)) (zsrc (fld 16 w))]⟩

/-- `MOV` of a register. -/
def c_movx : Class where
  mask := 0xFFE0FFE0#32
  value := 0xAA0003E0#32
  ins w := if fld 0 w ≠ 31#5 ∧ fld 16 w ≠ 31#5 then
      some ⟨false, [.addc (fld 0 w) (fld 16 w) 0]⟩
    else none

/-- `MOVZ` with no shift. -/
def c_movz : Class where
  mask := 0xFFE00000#32
  value := 0xD2800000#32
  ins w := if fld 0 w ≠ 31#5 then
      some ⟨false, [.setc (fld 0 w) ((BitVec.extractLsb' 5 16 w).toNat * 1)]⟩
    else none

/-- `LSL` by an immediate. -/
def c_lsl : Class where
  mask := 0xFFC00000#32
  value := 0xD3400000#32
  ins w := if fld 0 w ≠ 31#5 ∧
        (BitVec.extractLsb' 10 6 w).toNat + 1 = (BitVec.extractLsb' 16 6 w).toNat then
      some (.gen (fld 0 w) .lsl (64 - (BitVec.extractLsb' 16 6 w).toNat) (zsrc (fld 5 w)) (.c 0))
    else none

/-- `LDR` of a vector at an offset. -/
def c_ldrq : Class where
  mask := 0xFFC00000#32
  value := 0x3DC00000#32
  ins w := some (.one false .ldq 16 (fld 0 w) (fld 5 w)
        .imm (BitVec.ofNat 64 ((BitVec.extractLsb' 10 12 w).toNat * 16)))

/-- `LDR` of a vector, post-index. -/
def c_ldrq_post : Class where
  mask := 0xFFE00C00#32
  value := 0x3CC00400#32
  ins w := some (.one false .ldq 16 (fld 0 w) (fld 5 w) .post (sign_ext (BitVec.extractLsb' 12 9 w)))

/-- `LDP` of vectors at an offset. -/
def c_ldpq : Class where
  mask := 0xFFC00000#32
  value := 0xAD400000#32
  ins w := if fld 0 w ≠ fld 10 w then
      some (.two false .ldq 16 (fld 0 w) (fld 10 w) (fld 5 w)
        .imm (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 16)))
    else none

/-- `LDP` of vectors, post-index. -/
def c_ldpq_post : Class where
  mask := 0xFFC00000#32
  value := 0xACC00000#32
  ins w := if fld 0 w ≠ fld 10 w then
      some (.two false .ldq 16 (fld 0 w) (fld 10 w) (fld 5 w)
        .post (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 16)))
    else none

/-- `LDP` of low halves of vectors at an offset. -/
def c_ldpd : Class where
  mask := 0xFFC00000#32
  value := 0x6D400000#32
  ins w := if fld 0 w ≠ fld 10 w then
      some (.two false .ldd 8 (fld 0 w) (fld 10 w) (fld 5 w)
        .imm (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 8)))
    else none

/-- `LDR` of a register at an offset. -/
def c_ldrx : Class where
  mask := 0xFFC00000#32
  value := 0xF9400000#32
  ins w := if fld 0 w ≠ 31#5 ∧ fld 0 w ≠ fld 5 w then
      some (.one false .ldx 8 (fld 0 w) (fld 5 w)
        .imm (BitVec.ofNat 64 ((BitVec.extractLsb' 10 12 w).toNat * 8)))
    else none

/-- `LDR` of a register, post-index. -/
def c_ldrx_post : Class where
  mask := 0xFFE00C00#32
  value := 0xF8400400#32
  ins w := if fld 0 w ≠ 31#5 ∧ fld 0 w ≠ fld 5 w then
      some (.one false .ldx 8 (fld 0 w) (fld 5 w) .post (sign_ext (BitVec.extractLsb' 12 9 w)))
    else none

/-- `LDP` of registers at an offset. -/
def c_ldpx : Class where
  mask := 0xFFC00000#32
  value := 0xA9400000#32
  ins w := if fld 0 w ≠ 31#5 ∧ fld 10 w ≠ 31#5 ∧ fld 0 w ≠ fld 5 w ∧ fld 10 w ≠ fld 5 w ∧
      fld 0 w ≠ fld 10 w then
      some (.two false .ldx 8 (fld 0 w) (fld 10 w) (fld 5 w)
        .imm (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 8)))
    else none

/-- `STR` of a vector at an offset. -/
def c_strq : Class where
  mask := 0xFFC00000#32
  value := 0x3D800000#32
  ins w := some (.one true .stq 16 (fld 0 w) (fld 5 w)
        .imm (BitVec.ofNat 64 ((BitVec.extractLsb' 10 12 w).toNat * 16)))

/-- `STP` of vectors at an offset. -/
def c_stpq : Class where
  mask := 0xFFC00000#32
  value := 0xAD000000#32
  ins w := some (.two true .stq 16 (fld 0 w) (fld 10 w) (fld 5 w)
        .imm (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 16)))

/-- `STP` of vectors, post-index. -/
def c_stpq_post : Class where
  mask := 0xFFC00000#32
  value := 0xAC800000#32
  ins w := some (.two true .stq 16 (fld 0 w) (fld 10 w) (fld 5 w)
        .post (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 16)))

/-- `STP` of low halves of vectors at an offset. -/
def c_stpd : Class where
  mask := 0xFFC00000#32
  value := 0x6D000000#32
  ins w := some (.two true .std 8 (fld 0 w) (fld 10 w) (fld 5 w)
        .imm (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 8)))

/-- `STR` of a register at an offset. -/
def c_strx : Class where
  mask := 0xFFC00000#32
  value := 0xF9000000#32
  ins w := if fld 0 w ≠ 31#5 ∧ fld 0 w ≠ fld 5 w then
      some (.one true .stx 8 (fld 0 w) (fld 5 w)
        .imm (BitVec.ofNat 64 ((BitVec.extractLsb' 10 12 w).toNat * 8)))
    else none

/-- `STP` of registers at an offset. -/
def c_stpx : Class where
  mask := 0xFFC00000#32
  value := 0xA9000000#32
  ins w := if fld 0 w ≠ 31#5 ∧ fld 10 w ≠ 31#5 ∧ fld 0 w ≠ fld 5 w ∧ fld 10 w ≠ fld 5 w ∧
      fld 0 w ≠ fld 10 w then
      some (.two true .stx 8 (fld 0 w) (fld 10 w) (fld 5 w)
        .imm (BitVec.ofInt 64 ((BitVec.extractLsb' 15 7 w).toInt * 8)))
    else none

/-- `MLA` by element, of 16 bits. -/
def c_mlah : Class where
  mask := 0xFFC0F400#32
  value := 0x6F400000#32
  ins w := some (.vec (fld 0 w) .mlah
    (4 * (BitVec.extractLsb' 11 1 w).toNat + 2 * (BitVec.extractLsb' 21 1 w).toNat +
      (BitVec.extractLsb' 20 1 w).toNat)
    (.q (fld 0 w)) (.q (fld 5 w)) (.q (zero_ext (BitVec.extractLsb' 16 4 w))))

/-- `SDOT` by element. -/
def c_sdot : Class where
  mask := 0xFFC0F400#32
  value := 0x4F80E000#32
  ins w := some (.vec (fld 0 w) .sdot
    (2 * (BitVec.extractLsb' 11 1 w).toNat + (BitVec.extractLsb' 21 1 w).toNat) (.q (fld 0 w))
    (.q (fld 5 w)) (.q (fld 16 w)))

/-- `uzp1b` of vectors. -/
def c_uzp1b : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E001800#32
  ins w := some (.vec (fld 0 w) .uzp1b 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `uzp2b` of vectors. -/
def c_uzp2b : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E005800#32
  ins w := some (.vec (fld 0 w) .uzp2b 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `uzp1h` of vectors. -/
def c_uzp1h : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E401800#32
  ins w := some (.vec (fld 0 w) .uzp1h 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `uzp1s` of vectors. -/
def c_uzp1s : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E801800#32
  ins w := some (.vec (fld 0 w) .uzp1s 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `uzp2s` of vectors. -/
def c_uzp2s : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E805800#32
  ins w := some (.vec (fld 0 w) .uzp2s 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `add64` of vectors. -/
def c_add64 : Class where
  mask := 0xFFE0FC00#32
  value := 0x4EE08400#32
  ins w := some (.vec (fld 0 w) .add64 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `bic` of vectors. -/
def c_bic : Class where
  mask := 0xFFE0FC00#32
  value := 0x4E601C00#32
  ins w := some (.vec (fld 0 w) .bic 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `rax1` of vectors. -/
def c_rax1 : Class where
  mask := 0xFFE0FC00#32
  value := 0xCE608C00#32
  ins w := some (.vec (fld 0 w) .rax1 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `cmhi16` of vectors. -/
def c_cmhi16 : Class where
  mask := 0xFFE0FC00#32
  value := 0x6E603400#32
  ins w := some (.vec (fld 0 w) .cmhi16 0 (.q (fld 5 w)) (.q (fld 16 w)) (.c 0))

/-- `bcax` of vectors. -/
def c_bcax : Class where
  mask := 0xFFE08000#32
  value := 0xCE200000#32
  ins w := some (.vec (fld 0 w) .bcax 0 (.q (fld 5 w)) (.q (fld 16 w)) (.q (fld 10 w)))

/-- `eor3` of vectors. -/
def c_eor3 : Class where
  mask := 0xFFE08000#32
  value := 0xCE000000#32
  ins w := some (.vec (fld 0 w) .eor3 0 (.q (fld 5 w)) (.q (fld 16 w)) (.q (fld 10 w)))

/-- `XAR`. -/
def c_xar : Class where
  mask := 0xFFE00000#32
  value := 0xCE800000#32
  ins w := some (.vec (fld 0 w) .xar (BitVec.extractLsb' 10 6 w).toNat (.q (fld 5 w))
    (.q (fld 16 w)) (.c 0))

/-- `sri64` by an immediate. -/
def c_sri64 : Class where
  mask := 0xFFC0FC00#32
  value := 0x6F404400#32
  ins w := some (.vec (fld 0 w) .sri64 (64 - (BitVec.extractLsb' 16 6 w).toNat) (.q (fld 0 w))
    (.q (fld 5 w)) (.c 0))

/-- `shl64` by an immediate. -/
def c_shl64 : Class where
  mask := 0xFFC0FC00#32
  value := 0x4F405400#32
  ins w := some (.vec (fld 0 w) .shl64 (BitVec.extractLsb' 16 6 w).toNat (.q (fld 5 w)) (.c 0)
    (.c 0))

/-- `shl32` by an immediate. -/
def c_shl32 : Class where
  mask := 0xFFE0FC00#32
  value := 0x4F205400#32
  ins w := some (.vec (fld 0 w) .shl32 (BitVec.extractLsb' 16 5 w).toNat (.q (fld 5 w)) (.c 0)
    (.c 0))

/-- `shl16` by an immediate. -/
def c_shl16 : Class where
  mask := 0xFFF0FC00#32
  value := 0x4F105400#32
  ins w := some (.vec (fld 0 w) .shl16 (BitVec.extractLsb' 16 4 w).toNat (.q (fld 5 w)) (.c 0)
    (.c 0))

/-- `DUP` of an element. -/
def c_duph : Class where
  mask := 0xFFE3FC00#32
  value := 0x4E020400#32
  ins w := some (.vec (fld 0 w) .duph (BitVec.extractLsb' 18 3 w).toNat (.q (fld 5 w)) (.c 0)
    (.c 0))

/-- `DUP` of the low 16 bits of a register. -/
def c_dupxh : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E020C00#32
  ins w := some (.vec (fld 0 w) .dupxh 0 (zsrc (fld 5 w)) (.c 0) (.c 0))

/-- `DUP` of a register. -/
def c_dupxd : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E080C00#32
  ins w := some (.vec (fld 0 w) .dupxd 0 (zsrc (fld 5 w)) (.c 0) (.c 0))

/-- `INS` of a register in half 0. -/
def c_insd0 : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E081C00#32
  ins w := some (.vec (fld 0 w) .insd 0 (.q (fld 0 w)) (zsrc (fld 5 w)) (.c 0))

/-- `UMOV` of half 0. -/
def c_umov0 : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E083C00#32
  ins w := if fld 0 w ≠ 31#5 then
      some (.gen (fld 0 w) .half 0 (.q (fld 5 w)) (.c 0))
    else none

/-- `INS` of a register in half 1. -/
def c_insd1 : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E181C00#32
  ins w := some (.vec (fld 0 w) .insd 64 (.q (fld 0 w)) (zsrc (fld 5 w)) (.c 0))

/-- `UMOV` of half 1. -/
def c_umov1 : Class where
  mask := 0xFFFFFC00#32
  value := 0x4E183C00#32
  ins w := if fld 0 w ≠ 31#5 then
      some (.gen (fld 0 w) .half 1 (.q (fld 5 w)) (.c 0))
    else none

/-- `MOVI` of zero to both halves. -/
def c_movi0 : Class where
  mask := 0xFFFFFFE0#32
  value := 0x6F00E400#32
  ins w := some (.vec (fld 0 w) .movi 0 (.c 0) (.c 0) (.c 0))

/-- `MOVI` of a byte. -/
def c_movib : Class where
  mask := 0xFFF8FC00#32
  value := 0x4F00E400#32
  ins w := some (.vec (fld 0 w) .movi 0 (.c (replicate_to
      (glue (BitVec.extractLsb' 16 3 w) (fld 5 w) : BitVec 8) : BitVec 64).toNat)
      (.c 0) (.c 0))

/-- `EXTR`, which is `ROR` where the two operands are one register. -/
def c_ror : Class where
  mask := 0xFFE00000#32
  value := 0x93C00000#32
  ins w := if fld 0 w ≠ 31#5 then
      some (if fld 5 w = fld 16 w then
        .gen (fld 0 w) .ror (BitVec.extractLsb' 10 6 w).toNat (zsrc (fld 5 w)) (.c 0)
      else
        .gen (fld 0 w) .extr (BitVec.extractLsb' 10 6 w).toNat (zsrc (fld 5 w)) (zsrc (fld 16 w)))
    else none

/-- `NOP`. -/
def c_nop : Class where
  mask := 0xFFFFFFFF#32
  value := 0xD503201F#32
  ins _ := some ⟨false, []⟩

/-- The classes, in the order in which `classify` tries them. -/
def classes : List Class :=
  [c_aese, c_aesmc, c_mlah, c_sdot, c_eorx_ror, c_bicx_ror, c_eor, c_xar,
   c_bcax, c_bic, c_sri64, c_shl64, c_rax1, c_eor3, c_ldrq, c_ldrq_post, c_ldpq,
   c_ldpq_post, c_trn1b, c_trn2b, c_trn1h, c_trn2h, c_uzp1b, c_uzp2b, c_and, c_add16,
   c_sub16, c_trn1s, c_trn2s, c_trn1d, c_trn2d, c_ror, c_addr, c_addi, c_subi, c_subsi,
   c_cmpr, c_movx, c_movz, c_lsl, c_ldpd, c_ldrx, c_ldrx_post, c_ldpx, c_strq, c_stpq,
   c_stpq_post, c_stpd, c_strx, c_stpx, c_uzp1h, c_uzp1s, c_uzp2s, c_add64, c_cmhi16,
   c_shl32, c_shl16, c_duph, c_dupxh, c_dupxd, c_insd0, c_umov0, c_insd1, c_umov1,
   c_movi0, c_movib, c_nop]

/-- The reading of words as instructions. -/
def dec : BitVec 32 → Option Ins := classify classes

end FrodoAsm.Arm.Term

namespace FrodoAsm.Arm

open Term trace_event

/-- The state after a branch to `t`. The program counter of `s` is past the branch. -/
def jump_to (s : ArmState) (t : BitVec 64) : ArmState :=
  { s with PC := t, events := Jumps (s.PC - 4) t :: s.events }

/-- The offset in bytes that bits 5 to 23 of a conditional branch give. -/
def branch_offset (w : BitVec 32) : BitVec 64 :=
  sign_ext (BitVec.ofNat 21 ((BitVec.extractLsb' 5 19 w).toNat * 4))

/-- The conditional branch `w`, taken where `c` holds. -/
def branch_if (c : ArmState → Bool) (w : BitVec 32) (s s' : ArmState) : Prop :=
  s' = jump_to s (if c s then s.PC - 4 + branch_offset w else s.PC)

/-- The steps of a word, from a state whose program counter is past the word: `B.NE`, `CBZ`,
`RET`, or a word of a class. A branch to the next word is refused. -/
def decode (w : BitVec 32) : Option (ArmState → ArmState → Prop) :=
  if w &&& 0xFF00001F#32 = 0x54000001#32 then
    if BitVec.extractLsb' 5 19 w = 1 then none else some (branch_if (fun s => !s.z) w)
  else if w &&& 0xFF000000#32 = 0xB4000000#32 then
    if BitVec.extractLsb' 5 19 w = 1 then none
    else some (branch_if (fun s => ((zsrc (fld 0 w)).read s).x == 0#64) w)
  else if w = 0xD65F03C0#32 then some fun s s' => s' = jump_to s (s.registers 30#5)
  else (dec w).map Ins.rel

end FrodoAsm.Arm
