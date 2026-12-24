import Proof.Bridge.Arm.Rel

/-! # The instruction of the shared model for each class of the working model's decoder -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 Isa.A64.Decode FrodoAsm.Arm

abbrev fld (lo : Nat) (w : BitVec 32) : BitVec 5 := w.extractLsb' lo 5
abbrev reg (lo : Nat) (w : BitVec 32) : Nat := (fld lo w).toNat
abbrev imm6 (w : BitVec 32) : Nat := (w.extractLsb' 10 6).toNat
abbrev imm12 (w : BitVec 32) : W := BitVec.ofNat 64 (w.extractLsb' 10 12).toNat
abbrev off12 (k : Nat) (w : BitVec 32) : Addr := .off (orSp (fld 5 w)) ((w.extractLsb' 10 12).toNat * k : Nat)
abbrev off7 (k : Int) (w : BitVec 32) : Addr := .off (orSp (fld 5 w)) ((w.extractLsb' 15 7).toInt * k)
abbrev post7 (k : Int) (w : BitVec 32) : Addr := .post (orSp (fld 5 w)) ((w.extractLsb' 15 7).toInt * k)
abbrev post9 (w : BitVec 32) : Addr := .post (orSp (fld 5 w)) (w.extractLsb' 12 9).toInt
abbrev target (w : BitVec 32) : Operand :=
  .rel ((BitVec.ofNat 21 ((w.extractLsb' 5 19).toNat * 4)).signExtend 64 - 4)

/-- An instruction without an address of code. -/
abbrev plain (x : Ins) : Instr := { mn := .a x }

/-- An operation on three vector registers with elements of `e` bits. -/
abbrev three (op : V3) (e : Nat) (w : BitVec 32) : Instr :=
  plain (.v3 op ⟨e, 128 / e⟩ (reg 0 w) (reg 5 w) (reg 16 w))

namespace C

def aese : Pair where
  cls := Term.c_aese
  ins w := plain (.aes false (reg 0 w) (reg 5 w))

def aesmc : Pair where
  cls := Term.c_aesmc
  ins w := plain (.aesmc false (reg 0 w) (reg 5 w))

def mlah : Pair where
  cls := Term.c_mlah
  ins w := plain (.v3el .mla ⟨16, 8⟩ (reg 0 w) (reg 5 w) (w.extractLsb' 16 4).toNat
    (4 * (w.extractLsb' 11 1).toNat + 2 * (w.extractLsb' 21 1).toNat + (w.extractLsb' 20 1).toNat))

def sdot : Pair where
  cls := Term.c_sdot
  ins w := plain (.dot true true (reg 0 w) (reg 5 w) (reg 16 w)
    (some (2 * (w.extractLsb' 11 1).toNat + (w.extractLsb' 21 1).toNat)))

def eorx_ror : Pair where
  cls := Term.c_eorx_ror
  ins w := plain (.logic .eor false false true (reg 0 w) (reg 5 w) (.reg (reg 16 w) .ror (imm6 w)))

def bicx_ror : Pair where
  cls := Term.c_bicx_ror
  ins w := plain (.logic .and false true true (reg 0 w) (reg 5 w) (.reg (reg 16 w) .ror (imm6 w)))

def eor : Pair where
  cls := Term.c_eor
  ins w := three .eor 8 w

def xar : Pair where
  cls := Term.c_xar
  ins w := plain (.sha3 .xar (reg 0 w) (reg 5 w) (reg 16 w) 0 (imm6 w))

def bcax : Pair where
  cls := Term.c_bcax
  ins w := plain (.sha3 .bcax (reg 0 w) (reg 5 w) (reg 16 w) (reg 10 w) 0)

def bic : Pair where
  cls := Term.c_bic
  ins w := three .bic 8 w

def sri64 : Pair where
  cls := Term.c_sri64
  ins w := plain (.vshift .sri false ⟨64, 2⟩ (reg 0 w) (reg 5 w) (64 - (w.extractLsb' 16 6).toNat))

def shl64 : Pair where
  cls := Term.c_shl64
  ins w := plain (.vshift .shl false ⟨64, 2⟩ (reg 0 w) (reg 5 w) (w.extractLsb' 16 6).toNat)

def rax1 : Pair where
  cls := Term.c_rax1
  ins w := plain (.sha3 .rax1 (reg 0 w) (reg 5 w) (reg 16 w) 0 0)

def eor3 : Pair where
  cls := Term.c_eor3
  ins w := plain (.sha3 .eor3 (reg 0 w) (reg 5 w) (reg 16 w) (reg 10 w) 0)

def ldrq : Pair where
  cls := Term.c_ldrq
  ins w := plain (.vldr 16 (reg 0 w) (off12 16 w))

def ldrq_post : Pair where
  cls := Term.c_ldrq_post
  ins w := plain (.vldr 16 (reg 0 w) (post9 w))

def ldpq : Pair where
  cls := Term.c_ldpq
  ins w := plain (.vldp 16 (reg 0 w) (reg 10 w) (off7 16 w))

def ldpq_post : Pair where
  cls := Term.c_ldpq_post
  ins w := plain (.vldp 16 (reg 0 w) (reg 10 w) (post7 16 w))

def trn1b : Pair where
  cls := Term.c_trn1b
  ins w := three .trn1 8 w

def trn2b : Pair where
  cls := Term.c_trn2b
  ins w := three .trn2 8 w

def trn1h : Pair where
  cls := Term.c_trn1h
  ins w := three .trn1 16 w

def trn2h : Pair where
  cls := Term.c_trn2h
  ins w := three .trn2 16 w

def uzp1b : Pair where
  cls := Term.c_uzp1b
  ins w := three .uzp1 8 w

def uzp2b : Pair where
  cls := Term.c_uzp2b
  ins w := three .uzp2 8 w

def and : Pair where
  cls := Term.c_and
  ins w := three .and 8 w

def add16 : Pair where
  cls := Term.c_add16
  ins w := three .add 16 w

def sub16 : Pair where
  cls := Term.c_sub16
  ins w := three .sub 16 w

def trn1s : Pair where
  cls := Term.c_trn1s
  ins w := three .trn1 32 w

def trn2s : Pair where
  cls := Term.c_trn2s
  ins w := three .trn2 32 w

def trn1d : Pair where
  cls := Term.c_trn1d
  ins w := three .trn1 64 w

def trn2d : Pair where
  cls := Term.c_trn2d
  ins w := three .trn2 64 w

def ror : Pair where
  cls := Term.c_ror
  ins w := plain (.extr true (reg 0 w) (reg 5 w) (reg 16 w) (imm6 w))

def addr : Pair where
  cls := Term.c_addr
  ins w := plain (.addsub false false true (reg 0 w) (reg 5 w) (.reg (reg 16 w) .lsl (imm6 w)))

def addi : Pair where
  cls := Term.c_addi
  ins w := plain (.addsub false false true (orSp (fld 0 w)) (orSp (fld 5 w)) (.imm (imm12 w)))

def subi : Pair where
  cls := Term.c_subi
  ins w := plain (.addsub true false true (orSp (fld 0 w)) (orSp (fld 5 w)) (.imm (imm12 w)))

def subsi : Pair where
  cls := Term.c_subsi
  ins w := plain (.addsub true true true (reg 0 w) (orSp (fld 5 w)) (.imm (imm12 w)))

def cmpr : Pair where
  cls := Term.c_cmpr
  ins w := plain (.addsub true true true 31 (reg 5 w) (.reg (reg 16 w) .lsl 0))

def movx : Pair where
  cls := Term.c_movx
  ins w := plain (.logic .orr false false true (reg 0 w) 31 (.reg (reg 16 w) .lsl 0))

def movz : Pair where
  cls := Term.c_movz
  ins w := plain (.movw .movz true (reg 0 w) (w.extractLsb' 5 16).toNat 0)

def lsl : Pair where
  cls := Term.c_lsl
  ins w := plain (.bitfield .ubfm true (reg 0 w) (reg 5 w) (w.extractLsb' 16 6).toNat (imm6 w))

def ldpd : Pair where
  cls := Term.c_ldpd
  ins w := plain (.vldp 8 (reg 0 w) (reg 10 w) (off7 8 w))

def ldrx : Pair where
  cls := Term.c_ldrx
  ins w := plain (.ld 8 false true (reg 0 w) (off12 8 w))

def ldrx_post : Pair where
  cls := Term.c_ldrx_post
  ins w := plain (.ld 8 false true (reg 0 w) (post9 w))

def ldpx : Pair where
  cls := Term.c_ldpx
  ins w := plain (.ldp 8 (reg 0 w) (reg 10 w) (off7 8 w))

def strq : Pair where
  cls := Term.c_strq
  ins w := plain (.vstr 16 (reg 0 w) (off12 16 w))

def stpq : Pair where
  cls := Term.c_stpq
  ins w := plain (.vstp 16 (reg 0 w) (reg 10 w) (off7 16 w))

def stpq_post : Pair where
  cls := Term.c_stpq_post
  ins w := plain (.vstp 16 (reg 0 w) (reg 10 w) (post7 16 w))

def stpd : Pair where
  cls := Term.c_stpd
  ins w := plain (.vstp 8 (reg 0 w) (reg 10 w) (off7 8 w))

def strx : Pair where
  cls := Term.c_strx
  ins w := plain (.st 8 (reg 0 w) (off12 8 w))

def stpx : Pair where
  cls := Term.c_stpx
  ins w := plain (.stp 8 (reg 0 w) (reg 10 w) (off7 8 w))

def uzp1h : Pair where
  cls := Term.c_uzp1h
  ins w := three .uzp1 16 w

def uzp1s : Pair where
  cls := Term.c_uzp1s
  ins w := three .uzp1 32 w

def uzp2s : Pair where
  cls := Term.c_uzp2s
  ins w := three .uzp2 32 w

def add64 : Pair where
  cls := Term.c_add64
  ins w := three .add 64 w

def cmhi16 : Pair where
  cls := Term.c_cmhi16
  ins w := three .cmhi 16 w

def shl32 : Pair where
  cls := Term.c_shl32
  ins w := plain (.vshift .shl false ⟨32, 4⟩ (reg 0 w) (reg 5 w) (w.extractLsb' 16 5).toNat)

def shl16 : Pair where
  cls := Term.c_shl16
  ins w := plain (.vshift .shl false ⟨16, 8⟩ (reg 0 w) (reg 5 w) (w.extractLsb' 16 4).toNat)

def duph : Pair where
  cls := Term.c_duph
  ins w := plain (.dupEl ⟨16, 8⟩ (reg 0 w) (reg 5 w) (w.extractLsb' 18 3).toNat)

def dupxh : Pair where
  cls := Term.c_dupxh
  ins w := plain (.dupGen ⟨16, 8⟩ (reg 0 w) (reg 5 w))

def dupxd : Pair where
  cls := Term.c_dupxd
  ins w := plain (.dupGen ⟨64, 2⟩ (reg 0 w) (reg 5 w))

def insd0 : Pair where
  cls := Term.c_insd0
  ins w := plain (.insGen 64 (reg 0 w) 0 (reg 5 w))

def umov0 : Pair where
  cls := Term.c_umov0
  ins w := plain (.umov 64 (reg 0 w) (reg 5 w) 0)

def insd1 : Pair where
  cls := Term.c_insd1
  ins w := plain (.insGen 64 (reg 0 w) 1 (reg 5 w))

def umov1 : Pair where
  cls := Term.c_umov1
  ins w := plain (.umov 64 (reg 0 w) (reg 5 w) 1)

def movi0 : Pair where
  cls := Term.c_movi0
  ins w := plain (.movi true (reg 0 w) 0)

def movib : Pair where
  cls := Term.c_movib
  ins w := plain (.movi true (reg 0 w)
    (BitVec.ofNat 64 ((w.extractLsb' 16 3 ++ w.extractLsb' 5 5).toNat * 0x101010101010101)))

def nop : Pair where
  cls := Term.c_nop
  ins _ := plain .nop

end C

/-- The pairs, in the order of the working model's classes. -/
def pairs : List Pair :=
  [C.aese, C.aesmc, C.mlah, C.sdot, C.eorx_ror, C.bicx_ror, C.eor, C.xar, C.bcax, C.bic,
    C.sri64, C.shl64, C.rax1, C.eor3, C.ldrq, C.ldrq_post, C.ldpq, C.ldpq_post, C.trn1b,
    C.trn2b, C.trn1h, C.trn2h, C.uzp1b, C.uzp2b, C.and, C.add16, C.sub16, C.trn1s, C.trn2s,
    C.trn1d, C.trn2d, C.ror, C.addr, C.addi, C.subi, C.subsi, C.cmpr, C.movx, C.movz, C.lsl,
    C.ldpd, C.ldrx, C.ldrx_post, C.ldpx, C.strq, C.stpq, C.stpq_post, C.stpd, C.strx, C.stpx,
    C.uzp1h, C.uzp1s, C.uzp2s, C.add64, C.cmhi16, C.shl32, C.shl16, C.duph, C.dupxh, C.dupxd,
    C.insd0, C.umov0, C.insd1, C.umov1, C.movi0, C.movib, C.nop]

/-- The instruction of a word in the first pair whose class has the word. -/
def pick : List Pair → BitVec 32 → Option Instr
  | [], _ => none
  | p :: ps, w =>
    cond (Nat.beq (Nat.land w.toNat p.cls.mask.toNat) p.cls.value.toNat)
      ((p.cls.ins w).map fun _ => p.ins w) (pick ps w)

/-- B.NE -/
abbrev bne (w : BitVec 32) : Instr := { mn := .a (.bcond .ne), ops := [target w] }

/-- CBZ -/
abbrev cbz (w : BitVec 32) : Instr := { mn := .a (.cbz false true (reg 0 w)), ops := [target w] }

/-- The instruction of the shared model for a word that the working model reads. -/
def shared (w : BitVec 32) : Option Instr :=
  if w &&& 0xFF00001F#32 = 0x54000001#32 then
    if w.extractLsb' 5 19 = 1 then none else some (bne w)
  else if w &&& 0xFF000000#32 = 0xB4000000#32 then
    if w.extractLsb' 5 19 = 1 then none else some (cbz w)
  else if w = 0xD65F03C0#32 then some (plain .ret)
  else pick pairs w

end FrodoAsm.Bridge.Arm
