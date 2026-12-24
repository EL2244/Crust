import Proof.Arm.FrodoVec
import Proof.Model.Arm.Ops

/-!
# The lanes of the operations of a symbolic run

Each lemma gives a lane of what an operation of `FQ` computes by the lanes of its operands. The
name has the lane and the operation. The lemmas are those of `Proof/Arm/FrodoVec.lean` and
`Proof/Common/Lanes8x16.lean` at the terms of `FQ.eval`.
-/

namespace FrodoAsm.Arm.Term.FQ

/-- `mlah`. -/
theorem lane8_mlah (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.mlah.eval k a b c) j =
      lane8 a.q j + lane8 b.q j * lane8 c.q k :=
  lane8_mla_element _ _ _ k j hj

/-- `add16`. -/
theorem lane8_add16 (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.add16.eval k a b c) j =
      lane8 a.q j + lane8 b.q j :=
  lane8_both8 _ _ _ j hj

/-- `sub16`. -/
theorem lane8_sub16 (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.sub16.eval k a b c) j =
      lane8 a.q j - lane8 b.q j :=
  lane8_both8 _ _ _ j hj

/-- `shl16`. -/
theorem lane8_shl16 (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.shl16.eval k a b c) j =
      lane8 a.q j <<< k :=
  lane8_each8 (· <<< k) a.q j hj

/-- `duph`. -/
theorem lane8_duph (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.duph.eval k a b c) j =
      lane8 a.q k :=
  lane8_duplicate _ j hj

/-- `dupxh`. -/
theorem lane8_dupxh (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.dupxh.eval k a b c) j =
      a.x.setWidth 16 :=
  lane8_duplicate _ j hj

/-- `cmhi16`. -/
theorem lane8_cmhi16 (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.cmhi16.eval k a b c) j =
      if (lane8 a.q j).toNat > (lane8 b.q j).toNat then -1#16 else 0#16 :=
  (lane8_both8 _ _ _ j hj).trans (ones_if_above_eq _ _)

/-- `eor`. -/
theorem lane8_eor (k : Nat) (a b c : V) (j : Nat) :
    lane8 (FQ.eor.eval k a b c) j = lane8 a.q j ^^^ lane8 b.q j :=
  bits_at_eor _ _ _ _

/-- `eor`. -/
theorem laneD_eor (k : Nat) (a b c : V) (j : Nat) :
    laneD (FQ.eor.eval k a b c) j = laneD a.q j ^^^ laneD b.q j :=
  bits_at_eor _ _ _ _

/-- `and`. -/
theorem lane8_and (k : Nat) (a b c : V) (j : Nat) :
    lane8 (FQ.and.eval k a b c) j = lane8 a.q j &&& lane8 b.q j :=
  bits_at_and _ _ _ _

/-- `sdot`. -/
theorem laneS_sdot (k : Nat) (a b c : V) (j : Nat) (hj : j < 4) :
    laneS (FQ.sdot.eval k a b c) j =
      laneS a.q j + dot4 (laneS b.q j) (laneS c.q k) :=
  laneS_dot_element dot4 a.q b.q c.q k j hj

/-- `shl32`. -/
theorem laneS_shl32 (k : Nat) (a b c : V) (j : Nat) (hj : j < 4) :
    laneS (FQ.shl32.eval k a b c) j =
      laneS a.q j <<< k :=
  laneS_each4 (· <<< k) a.q j hj

/-- `add64`. -/
theorem laneD_add64 (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.add64.eval k a b c) j =
      laneD a.q j + laneD b.q j :=
  laneD_both2 _ _ _ j hj

/-- `shl64`. -/
theorem laneD_shl64 (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.shl64.eval k a b c) j =
      laneD a.q j <<< k :=
  laneD_each2 (fun x => (x <<< k)) a.q j hj

/-- `sri64`. -/
theorem laneD_sri64 (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.sri64.eval k a b c) j =
      shift_in k (laneD b.q j) (laneD a.q j) :=
  laneD_both2 (shift_in k) b.q a.q j hj

/-- `bic`. -/
theorem laneD_bic (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.bic.eval k a b c) j =
      laneD a.q j &&& ~~~(laneD b.q j) :=
  Arm.laneD_bic _ _ j hj

/-- `bcax`. -/
theorem laneD_bcax (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.bcax.eval k a b c) j =
      laneD a.q j ^^^ (laneD b.q j &&& ~~~(laneD c.q j)) :=
  Arm.laneD_bcax _ _ _ j hj

/-- `eor3`. -/
theorem laneD_eor3 (k : Nat) (a b c : V) (j : Nat) :
    laneD (FQ.eor3.eval k a b c) j = laneD a.q j ^^^ laneD b.q j ^^^ laneD c.q j :=
  by simp only [FQ.eval, Arm.laneD_eor]

/-- `rax1`. -/
theorem laneD_rax1 (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.rax1.eval k a b c) j =
      laneD a.q j ^^^ (laneD b.q j).rotateLeft 1 :=
  Arm.laneD_rax1 _ _ j hj

/-- `xar`. -/
theorem laneD_xar (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.xar.eval k a b c) j =
      (laneD a.q j ^^^ laneD b.q j).rotateRight k :=
  Arm.laneD_xar _ _ k j hj

/-- `dupxd`. -/
theorem laneD_dupxd (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.dupxd.eval k a b c) j =
      a.x :=
  laneD_duplicate _ j hj

/-- `insd` in half `i`. -/
theorem laneD_insd (i : Nat) (hi : i < 2) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.insd.eval (64 * i) a b c) j = if j = i then b.x else laneD a.q j :=
  laneD_insert _ _ i j hi hj

/-- `trn1b`. -/
theorem laneB_trn1b (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn1b.eval k a b c) j =
      if j % 2 = 0 then laneB a.q j else laneB b.q (j - 1) :=
  laneB_trn1_b _ _ j hj

/-- `trn2b`. -/
theorem laneB_trn2b (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn2b.eval k a b c) j =
      if j % 2 = 0 then laneB a.q (j + 1) else laneB b.q j :=
  laneB_trn2_b _ _ j hj

/-- `uzp1b`. -/
theorem laneB_uzp1b (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.uzp1b.eval k a b c) j =
      if j < 8 then laneB a.q (2 * j)
      else laneB b.q (2 * (j - 8)) :=
  laneB_uzp1_b _ _ j hj

/-- `uzp2b`. -/
theorem laneB_uzp2b (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.uzp2b.eval k a b c) j =
      if j < 8 then laneB a.q (2 * j + 1)
      else laneB b.q (2 * (j - 8) + 1) :=
  laneB_uzp2_b _ _ j hj

/-- `trn1h`. -/
theorem laneB_trn1h (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn1h.eval k a b c) j =
      if j / 2 % 2 = 0 then laneB a.q j else laneB b.q (j - 2) :=
  laneB_trn1_h _ _ j hj

/-- `trn2h`. -/
theorem laneB_trn2h (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn2h.eval k a b c) j =
      if j / 2 % 2 = 0 then laneB a.q (j + 2) else laneB b.q j :=
  laneB_trn2_h _ _ j hj

/-- `trn1h`. -/
theorem lane8_trn1h (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.trn1h.eval k a b c) j =
      if j % 2 = 0 then lane8 a.q j else lane8 b.q (j - 1) :=
  lane8_trn1_h _ _ j hj

/-- `uzp1h`. -/
theorem lane8_uzp1h (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.uzp1h.eval k a b c) j =
      if j < 4 then lane8 a.q (2 * j)
      else lane8 b.q (2 * (j - 4)) :=
  lane8_uzp1_h _ _ j hj

/-- `trn1s`. -/
theorem laneB_trn1s (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn1s.eval k a b c) j =
      if j / 4 % 2 = 0 then laneB a.q j else laneB b.q (j - 4) :=
  laneB_trn1_s _ _ j hj

/-- `trn2s`. -/
theorem laneB_trn2s (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn2s.eval k a b c) j =
      if j / 4 % 2 = 0 then laneB a.q (j + 4) else laneB b.q j :=
  laneB_trn2_s _ _ j hj

/-- `uzp1s`. -/
theorem laneB_uzp1s (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.uzp1s.eval k a b c) j =
      if j < 8 then laneB a.q (j / 4 * 8 + j % 4)
      else laneB b.q ((j - 8) / 4 * 8 + (j - 8) % 4) :=
  laneB_uzp1_s _ _ j hj

/-- `uzp2s`. -/
theorem laneB_uzp2s (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.uzp2s.eval k a b c) j =
      if j < 8 then laneB a.q (j / 4 * 8 + 4 + j % 4)
      else laneB b.q ((j - 8) / 4 * 8 + 4 + (j - 8) % 4) :=
  laneB_uzp2_s _ _ j hj

/-- `trn1d`. -/
theorem laneB_trn1d (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn1d.eval k a b c) j =
      if j / 8 % 2 = 0 then laneB a.q j else laneB b.q (j - 8) :=
  laneB_trn1_d _ _ j hj

/-- `trn2d`. -/
theorem laneB_trn2d (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.trn2d.eval k a b c) j =
      if j / 8 % 2 = 0 then laneB a.q (j + 8) else laneB b.q j :=
  laneB_trn2_d _ _ j hj

/-- `trn1d`. -/
theorem laneD_trn1d (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.trn1d.eval k a b c) j =
      if j % 2 = 0 then laneD a.q j else laneD b.q (j - 1) :=
  laneD_trn1_d _ _ j hj

/-- `trn2d`. -/
theorem laneD_trn2d (k : Nat) (a b c : V) (j : Nat) (hj : j < 2) :
    laneD (FQ.trn2d.eval k a b c) j =
      if j % 2 = 0 then laneD a.q (j + 1) else laneD b.q j :=
  laneD_trn2_d _ _ j hj

end FrodoAsm.Arm.Term.FQ
